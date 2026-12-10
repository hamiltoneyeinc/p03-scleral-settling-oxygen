"""P03 multi-physics verification study: sandboxed JAX RK4 + SciPy DOP853 + 1D FV Monod + CalculiX CAX8 haptic FEA + JAX ABCD."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import math
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from fgo.ocularfe import (
    gci_three_mesh,
    generate_scleral_haptic_deck,
    parse_displacements,
    parse_total_rf,
    run_ccx_sandboxed,
)

SANDBOX_BIN = Path("/opt/formalgen-optics/bin/sandbox-sim.sh")
RUNS_DIR = Path("/opt/formalgen-optics/runs")


def _count_lean_theorems(lean_path: Path) -> int:
    return len(re.findall(r"^\s*theorem\s+\w+", lean_path.read_text(encoding="utf-8"), flags=re.M))


def _solve_haptic_area_mean(tag: str, E_conj_mpa: float, p_haptic_mpa: float, nz: int, nt: int) -> dict:
    deck, meta = generate_scleral_haptic_deck(
        E_conj_mpa=E_conj_mpa,
        p_haptic_mpa=p_haptic_mpa,
        ne_zone_r=nz,
        ne_t_sclera=nt,
        ne_t_conj=nt,
    )
    res = run_ccx_sandboxed(tag, deck, timeout_s=120, threads=1)
    assert res["finished"], res["stderr_tail"]
    rf_mN = abs(parse_total_rf(res["dat_text"], "BOT")[-1][2]) * 180.0 * 1000.0
    rf_rel_err = abs(rf_mN - meta["exact_force_mN"]) / meta["exact_force_mN"]
    u_map = parse_displacements(res["dat_text"], "HAPTIC_TOP")[-1][1]
    pts = sorted([(meta["haptic_top_r"][nid], abs(u_map[nid][1]) * 1000.0) for nid in meta["haptic_top_nids"]])
    rs = np.array([p[0] for p in pts], dtype=np.float64)
    us = np.array([p[1] for p in pts], dtype=np.float64)
    # Composite Simpson quadrature matching quadratic CAX8 surface shape functions (Rayleigh-Ritz monotone functional!)
    num = 0.0
    den = 0.0
    for k in range(0, len(rs) - 2, 2):
        h = rs[k + 2] - rs[k]
        num += (h / 6.0) * (rs[k] * us[k] + 4.0 * rs[k + 1] * us[k + 1] + rs[k + 2] * us[k + 2])
        den += (h / 6.0) * (rs[k] + 4.0 * rs[k + 1] + rs[k + 2])
    return {
        "n_elems": meta["n_elems"],
        "u_area_mean_um": float(num / den),
        "rf_mN": float(rf_mN),
        "rf_rel_err": float(rf_rel_err),
    }


def _run_sandboxed_worker(expected_path: Path, worker_script: Path) -> dict:
    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="p03_worker_", dir=str(RUNS_DIR)) as tmp:
        tp = Path(tmp)
        in_dir = tp / "in"
        out_dir = tp / "out"
        in_dir.mkdir()
        out_dir.mkdir()
        shutil.copy2(expected_path, in_dir / "expected.json")
        shutil.copy2(worker_script, in_dir / "worker.py")
        env = {"PATH": "/usr/bin:/bin", "FGO_TIMEOUT": "180", "FGO_THREADS": "1"}
        proc = subprocess.run(
            [
                str(SANDBOX_BIN),
                "p03_math_worker",
                str(in_dir),
                str(out_dir),
                "--",
                "/opt/formalgen-optics/.venv/bin/python",
                "/in/worker.py",
                "/in/expected.json",
                "/out/worker_out.json",
            ],
            env=env,
            capture_output=True,
            text=True,
        )
        assert proc.returncode == 0 and (out_dir / "worker_out.json").exists(), f"Sandboxed worker failed:\n{proc.stdout}\n{proc.stderr}"
        return json.loads((out_dir / "worker_out.json").read_text(encoding="utf-8"))


def run_p03_study(expected_path: Path, out_dir: Path) -> dict:
    in_dir = expected_path.parent
    ws_root = in_dir.parent.parent
    expected = json.loads(expected_path.read_text(encoding="utf-8"))
    tol = expected["tolerances"]
    fp = expected["frozen_parameters"]
    out_dir.mkdir(parents=True, exist_ok=True)

    fg_dyn = json.loads((in_dir / "formalgen_dyn/driver_summary.json").read_text(encoding="utf-8"))
    fg_o2 = json.loads((in_dir / "formalgen_o2/driver_summary.json").read_text(encoding="utf-8"))
    core_p03_theorems = _count_lean_theorems(ws_root / "lean/OptoFormalCore/ScleralTransport.lean")
    core_tear_theorems = _count_lean_theorems(ws_root / "lean/OptoFormalCore/TearLens.lean")
    bridge_p03_theorems = _count_lean_theorems(ws_root / "lean/Projects/P03.lean")

    # Verify supplemental units Barrer SI conversion against expected.json
    sup_units = json.loads(Path("/opt/formalgen-optics/supplemental/units.json").read_text(encoding="utf-8"))
    barrer_err = abs(float(sup_units["aliases"]["barrer_Dk"]["scale"]) - fp["barrer_si"])

    # 1. Sandboxed JAX RK4 + SciPy DOP853 + 1D FV Oxygen + JAX ABCD Gullstrand
    w = _run_sandboxed_worker(expected_path, in_dir / "p03_sandbox_worker.py")

    # 2. Sandboxed CalculiX CAX8 Layered Conjunctiva-over-Sclera Haptic Indentation (r = 2.0 3-mesh GCI)
    p_hap = 0.0055  # 5.5 kPa seating pressure (0.391 N total lid+suction load over 71.16 mm^2 haptic annulus)
    haptic_meshes = [(4, 1), (8, 2), (16, 4)]
    with ThreadPoolExecutor(max_workers=4) as ex:
        futs = {
            (st, nz, nt): ex.submit(_solve_haptic_area_mean, f"p03_hap_{st}_{nz}", E_c, p_hap, nz, nt)
            for st, E_c in [("inst", 0.08), ("relax", 0.010)]
            for (nz, nt) in haptic_meshes
        }
        hap_raw = {k: v.result() for k, v in futs.items()}

    haptic_rows = []
    for nz, nt in haptic_meshes:
        ui = hap_raw[("inst", nz, nt)]
        ur = hap_raw[("relax", nz, nt)]
        haptic_rows.append({
            "mesh": f"{3*nz}x{2*nt}",
            "n_elems": ui["n_elems"],
            "u_inst_um": ui["u_area_mean_um"],
            "u_relax_um": ur["u_area_mean_um"],
            "s_inf_um": ur["u_area_mean_um"] - ui["u_area_mean_um"],
            "rf_rel_err": max(ui["rf_rel_err"], ur["rf_rel_err"]),
        })
    gci_haptic = gci_three_mesh(
        haptic_rows[0]["s_inf_um"],
        haptic_rows[1]["s_inf_um"],
        haptic_rows[2]["s_inf_um"],
        r21=2.0,
        r32=2.0,
    )
    haptic_max_rf_err = max(r["rf_rel_err"] for r in haptic_rows)

    # Extract key metrics
    rk4_800 = w["rk4_runs"]["800"]
    gci_monod = w["gci_monod"]
    monod_max_imb = max(
        max(g["flux_imbalance_rel"] for g in w["monod_grids"]),
        max(g["flux_imbalance_rel"] for g in w["monod_closed_grids"]),
    )
    steep_300 = next(c for c in w["gullstrand_cases"] if c["case"] == "steep_keratoconus" and c["dv_um"] == 300.0)
    norm_300 = next(c for c in w["gullstrand_cases"] if c["case"] == "normal_cornea" and c["dv_um"] == 300.0)
    closed_300 = next(r for r in w["o2_sweep"]["std_closed"] if r["vault_um"] == 300.0)
    open_std_300 = next(r for r in w["o2_sweep"]["std_open"] if r["vault_um"] == 300.0)
    open_thin_300 = next(r for r in w["o2_sweep"]["thin_highdk_open"] if r["vault_um"] == 300.0)
    win_250_160 = next(p for p in w["window_curves"]["250"] if p["dk_L"] == 160.0)
    win_450_100 = next(p for p in w["window_curves"]["450"] if p["dk_L"] == 100.0)
    # CalculiX-coupled moderate settling floor inside FormalGen's certified kappa >= 1.0 domain (kappa=1.0 m^-2 s^-1)
    s_ccx_8h_m = (haptic_rows[2]["s_inf_um"] * 1e-6) * (1.0 - math.exp(-fp["wear_horizon_s"] / fp["tau_baseline_s"]))
    target_hT_ccx = fp["v_min_clearance_m"] + s_ccx_8h_m
    kappa_low = 1.0
    h0_min_ccx_um = (target_hT_ccx / math.sqrt(1.0 - 2.0 * kappa_low * fp["wear_horizon_s"] * (target_hT_ccx ** 2))) * 1e6
    win_250_160_ccx_width_um = win_250_160["h0_max_um"] - h0_min_ccx_um

    # 3. Publication Figures
    # Figure 1: Settling Dynamics + Safe Initial-Vault Feasibility Window
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3), dpi=200)
    tf = w["traj_fig"]
    axes[0].plot(tf["t_hours"], tf["v_um"], "-", color="#16324f", linewidth=2.3, label="Net tear vault v(t) = h(t) − s(t)")
    axes[0].plot(tf["t_hours"], tf["h_um"], "--", color="#2b6cb0", linewidth=1.6, label="Stefan squeeze-film gap h(t)")
    axes[0].plot(tf["t_hours"], tf["s_um"], ":", color="#c47f17", linewidth=1.8, label="Viscoelastic settling s(t)")
    axes[0].axhline(fp["v_min_clearance_m"] * 1e6, color="#c53030", linestyle="-.", linewidth=1.4, label="Apical clearance floor v_min = 100 µm")
    axes[0].set_xlabel("Wear Time t (hours)")
    axes[0].set_ylabel("Vault / Displacement (µm)")
    axes[0].set_title("A. Coupled Scleral Settling Trajectory (8-Hour Wear)")
    axes[0].legend(frameon=False, fontsize=7.6)
    axes[0].grid(alpha=0.25)

    dk_vals = [p["dk_L"] for p in w["window_curves"]["250"]]
    for t_str, col, mk in [("250", "#2f855a", "o"), ("350", "#2b6cb0", "s"), ("450", "#c53030", "^")]:
        ymax = [p["h0_max_um"] for p in w["window_curves"][t_str]]
        axes[1].plot(dk_vals, ymax, marker=mk, color=col, linewidth=2.0, label=f"O₂ ceiling h₀_max (t_L = {t_str} µm)")
    axes[1].axhline(h0_min_ccx_um, color="#2f855a", linestyle="-.", linewidth=1.6, label=f"CalculiX creep floor h₀_min ({h0_min_ccx_um:.0f} µm)")
    axes[1].axhline(w["h0_min_um"], color="#16324f", linestyle="--", linewidth=1.6, label=f"Heavy settling floor h₀_min ({w['h0_min_um']:.0f} µm)")
    y250 = np.array([p["h0_max_um"] for p in w["window_curves"]["250"]])
    axes[1].fill_between(dk_vals, h0_min_ccx_um, np.maximum(y250, h0_min_ccx_um), color="#2f855a", alpha=0.16, label="Feasible window (250 µm, CalculiX creep)")
    axes[1].set_xlabel("Lens Oxygen Permeability Dk_L (Barrer)")
    axes[1].set_ylabel("Initial Tear-Reservoir Vault h₀ (µm)")
    axes[1].set_title("B. Safe-Vault Window vs. Collapse (p* = 76 mmHg)")
    axes[1].legend(frameon=False, fontsize=7.4)
    axes[1].grid(alpha=0.25)
    fig.tight_layout()
    fig.savefig(out_dir / "fig1_p03_settling_window.png", dpi=200)
    plt.close(fig)

    # Figure 2: Linear Lumped vs Nonlinear Monod O2 + Dual 3-Mesh Convergence
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.3), dpi=200)
    for key, col, lbl in [
        ("thin_highdk_open", "#2f855a", "250 µm, Dk 160 (open)"),
        ("std_open", "#2b6cb0", "350 µm, Dk 120 (open)"),
        ("thick_lowdk_open", "#c53030", "450 µm, Dk 100 (open)"),
        ("std_closed", "#805ad5", "350 µm, Dk 150 (closed 55 mmHg)"),
    ]:
        rows = w["o2_sweep"][key]
        vs = [r["vault_um"] for r in rows]
        axes[0].plot(vs, [r["monod_p_surf_mmHg"] for r in rows], "o-", color=col, linewidth=2.0, markersize=4, label=f"Monod FV: {lbl}")
        axes[0].plot(vs, [r["linear_matched_p_surf_mmHg"] for r in rows], "--", color=col, linewidth=1.2, alpha=0.65)
    axes[0].axhline(fp["p_star_holden_mertz_mmHg"], color="#111111", linestyle=":", linewidth=1.3, label="Holden-Mertz 76 mmHg ref.")
    axes[0].set_xlabel("Post-Lens Tear Vault v (µm)")
    axes[0].set_ylabel("Anterior Corneal Surface pO₂ (mmHg)")
    axes[0].set_title("A. Monod FV (solid) vs. Matched-p_aq Linear (dashed)")
    axes[0].legend(frameon=False, fontsize=7.0, loc="upper right")
    axes[0].grid(alpha=0.25)

    # Panel B: Relative distance to Richardson f_extrap across uniform r=2.0 3-mesh refinements (CalculiX + Monod FV)
    levels = [0, 1, 2]
    hap_errs = [abs(r["s_inf_um"] - gci_haptic["f_extrap"]) / gci_haptic["f_extrap"] * 100.0 for r in haptic_rows]
    mon_errs = [abs(g["p_surface_mmHg"] - gci_monod["f_extrap"]) / gci_monod["f_extrap"] * 100.0 for g in w["monod_grids"]]
    axes[1].semilogy(levels, hap_errs, "o-", color="#16324f", linewidth=2.1, label=f"CalculiX CAX8 haptic s_∞ (p={gci_haptic['observed_order']:.2f}, GCI={gci_haptic['gci_fine_rel']*100:.2f}%)")
    axes[1].semilogy(levels, mon_errs, "s-", color="#c47f17", linewidth=2.1, label=f"1D FV Monod p_s (p={gci_monod['observed_order']:.2f}, GCI={gci_monod['gci_fine_rel']*100:.4f}%)")
    axes[1].set_xticks(levels)
    axes[1].set_xticklabels(["Coarse (4h)", "Medium (2h)", "Fine (h)"])
    axes[1].set_ylabel("Relative Distance to Richardson f_extrap (%)")
    axes[1].set_title("B. Uniform r = 2.0 3-Mesh Convergence (CalculiX & 1D FV)")
    axes[1].legend(frameon=False, fontsize=7.5)
    axes[1].grid(alpha=0.25, which="both")
    fig.tight_layout()
    fig.savefig(out_dir / "fig2_p03_monod_vs_lumped.png", dpi=200)
    plt.close(fig)

    # 4. Frozen Gate Checks (NEVER loosened!)
    checks = [
        {"check_id": "supplemental_barrer_si_exact", "metric": "abs_err", "value": barrer_err, "limit": tol["frozen_analytical_abs_err_max"], "passed": barrer_err <= tol["frozen_analytical_abs_err_max"]},
        {"check_id": "jax_rk4_settling_accuracy", "metric": "max_abs_err_m", "value": rk4_800["max_v_err_m"], "limit": tol["rk4_max_abs_err_m_max"], "passed": rk4_800["max_v_err_m"] <= tol["rk4_max_abs_err_m_max"]},
        {"check_id": "jax_rk4_4th_order_ratio", "metric": "err_ratio_400_800", "value": w["rk4_ratio_400_800"], "limit": [tol["rk4_order_ratio_min"], tol["rk4_order_ratio_max"]], "passed": tol["rk4_order_ratio_min"] <= w["rk4_ratio_400_800"] <= tol["rk4_order_ratio_max"]},
        {"check_id": "scipy_dop853_cross_check", "metric": "max_abs_err_m", "value": w["scipy_max_err_m"], "limit": tol["scipy_cross_err_m_max"], "passed": w["scipy_max_err_m"] <= tol["scipy_cross_err_m_max"]},
        {"check_id": "fv_linear_vs_lean_exact", "metric": "rel_err", "value": w["fv_linear_rel_err"], "limit": tol["fv_linear_rel_err_max"], "passed": w["fv_linear_rel_err"] <= tol["fv_linear_rel_err_max"]},
        {"check_id": "fv_linear_flux_conservation", "metric": "rel_imbalance", "value": w["fv_linear_flux_imbalance_rel"], "limit": tol["fv_linear_flux_imbalance_rel_max"], "passed": w["fv_linear_flux_imbalance_rel"] <= tol["fv_linear_flux_imbalance_rel_max"]},
        {"check_id": "fv_monod_flux_conservation", "metric": "max_rel_imbalance", "value": monod_max_imb, "limit": tol["fv_monod_flux_imbalance_rel_max"], "passed": monod_max_imb <= tol["fv_monod_flux_imbalance_rel_max"]},
        {"check_id": "fv_monod_3grid_gci", "metric": "gci_fine_rel", "value": gci_monod["gci_fine_rel"], "limit": tol["fv_monod_gci_fine_rel_max"], "passed": gci_monod["status"] == "converged" and gci_monod["gci_fine_rel"] <= tol["fv_monod_gci_fine_rel_max"]},
        {"check_id": "fv_monod_closed_min_rel21", "metric": "rel_change_21", "value": w["closed_min_rel21"], "limit": tol["fv_monod_closed_min_rel21_max"], "passed": w["closed_min_rel21"] <= tol["fv_monod_closed_min_rel21_max"]},
        {"check_id": "monod_vs_linear_matched_divergence", "metric": "max_matched_div_mmHg", "value": w["max_matched_monod_linear_div_mmHg"], "limit": tol["monod_vs_linear_min_divergence_mmHg"], "passed": w["max_matched_monod_linear_div_mmHg"] >= tol["monod_vs_linear_min_divergence_mmHg"]},
        {"check_id": "ccx_haptic_3mesh_gci", "metric": "gci_fine_rel", "value": gci_haptic["gci_fine_rel"], "limit": tol["ccx_haptic_gci_fine_rel_max"], "passed": gci_haptic["status"] == "converged" and gci_haptic["gci_fine_rel"] <= tol["ccx_haptic_gci_fine_rel_max"]},
        {"check_id": "ccx_haptic_force_balance", "metric": "max_rf_rel_err", "value": haptic_max_rf_err, "limit": 0.005, "passed": haptic_max_rf_err <= 0.005},
        {"check_id": "ccx_haptic_physiological_settle", "metric": "s_inf_fine_um", "value": haptic_rows[2]["s_inf_um"], "limit": [tol["ccx_haptic_settle_min_um"], tol["ccx_haptic_settle_max_um"]], "passed": tol["ccx_haptic_settle_min_um"] <= haptic_rows[2]["s_inf_um"] <= tol["ccx_haptic_settle_max_um"]},
        {"check_id": "jax_abcd_gullstrand_vault_shift", "metric": "max_abs_err_D", "value": w["max_gullstrand_err_D"], "limit": tol["jax_gullstrand_abs_err_D_max"], "passed": w["max_gullstrand_err_D"] <= tol["jax_gullstrand_abs_err_D_max"]},
    ]
    assert all(c["passed"] for c in checks), f"P03 gate check failed: {checks}"

    results = {
        "fg_dyn_theorems": fg_dyn["num_theorems"],
        "fg_dyn_axioms_audited": fg_dyn["num_axioms_audited"],
        "fg_o2_theorems": fg_o2["num_theorems"],
        "fg_o2_axioms_audited": fg_o2["num_axioms_audited"],
        "core_p03_theorems": core_p03_theorems,
        "core_tear_theorems": core_tear_theorems,
        "bridge_p03_theorems": bridge_p03_theorems,
        "rk4_800_max_err_um": f"{rk4_800['max_v_err_m'] * 1e6:.2e}",
        "rk4_ratio_400_800": f"{w['rk4_ratio_400_800']:.2f}",
        "scipy_max_err_um": f"{w['scipy_max_err_m'] * 1e6:.2e}",
        "baseline_final_h_um": f"{rk4_800['final_h_um']:.1f}",
        "baseline_final_s_um": f"{rk4_800['final_s_um']:.1f}",
        "baseline_final_v_um": f"{rk4_800['final_v_um']:.1f}",
        "h0_min_um": f"{w['h0_min_um']:.1f}",
        "h0_min_ccx_um": f"{h0_min_ccx_um:.1f}",
        "win_250_160_max_um": f"{win_250_160['h0_max_um']:.1f}",
        "win_250_160_ccx_width_um": f"{win_250_160_ccx_width_um:.1f}",
        "win_250_160_width_um": f"{win_250_160['window_width_um']:.1f}",
        "win_450_100_max_um": f"{win_450_100['h0_max_um']:.1f}",
        "win_450_100_width_um": f"{win_450_100['window_width_um']:.1f}",
        "fv_linear_p_surf_mmHg": f"{w['fv_linear_num_p_surf_mmHg']:.2f}",
        "fv_linear_rel_err_pct": f"{w['fv_linear_rel_err'] * 100:.6f}",
        "fv_linear_flux_imbalance": f"{w['fv_linear_flux_imbalance_rel']:.2e}",
        "fv_monod_flux_imbalance": f"{monod_max_imb:.2e}",
        "monod_coarse_mmHg": f"{w['monod_grids'][0]['p_surface_mmHg']:.4f}",
        "monod_med_mmHg": f"{w['monod_grids'][1]['p_surface_mmHg']:.4f}",
        "monod_fine_mmHg": f"{w['monod_grids'][2]['p_surface_mmHg']:.4f}",
        "monod_extrap_mmHg": f"{gci_monod['f_extrap']:.4f}",
        "monod_obs_order": f"{gci_monod['observed_order']:.2f}",
        "monod_asym_ratio": f"{gci_monod['asymptotic_ratio']:.4f}",
        "monod_gci_fine_pct": f"{gci_monod['gci_fine_rel'] * 100:.4f}",
        "monod_gci_med_pct": f"{gci_monod['gci_med_rel'] * 100:.4f}",
        "monod_closed_min_coarse_mmHg": f"{w['monod_closed_grids'][0]['p_min_cornea_mmHg']:.4f}",
        "monod_closed_min_med_mmHg": f"{w['monod_closed_grids'][1]['p_min_cornea_mmHg']:.4f}",
        "monod_closed_min_fine_mmHg": f"{w['monod_closed_grids'][2]['p_min_cornea_mmHg']:.4f}",
        "monod_closed_min_rel21_pct": f"{w['closed_min_rel21'] * 100:.3f}",
        "monod_open_std_300_mmHg": f"{open_std_300['monod_p_surf_mmHg']:.1f}",
        "linear_open_std_300_mmHg": f"{open_std_300['linear_p_surf_mmHg']:.1f}",
        "linear_matched_open_std_300_mmHg": f"{open_std_300['linear_matched_p_surf_mmHg']:.1f}",
        "monod_open_thin_300_mmHg": f"{open_thin_300['monod_p_surf_mmHg']:.1f}",
        "monod_closed_300_surf_mmHg": f"{closed_300['monod_p_surf_mmHg']:.1f}",
        "monod_closed_300_min_mmHg": f"{closed_300['monod_p_min_cornea_mmHg']:.2f}",
        "linear_closed_300_surf_mmHg": f"{closed_300['linear_p_surf_mmHg']:.1f}",
        "linear_matched_closed_300_surf_mmHg": f"{closed_300['linear_matched_p_surf_mmHg']:.1f}",
        "max_matched_div_mmHg": f"{w['max_matched_monod_linear_div_mmHg']:.1f}",
        "max_matched_div_regime": w["max_matched_div_detail"]["regime"],
        "max_matched_div_vault_um": f"{w['max_matched_div_detail']['vault_um']:.0f}",
        "max_complete_div_mmHg": f"{w['max_complete_model_div_mmHg']:.1f}",
        "max_complete_div_regime": w["max_complete_div_detail"]["regime"],
        "max_complete_div_vault_um": f"{w['max_complete_div_detail']['vault_um']:.0f}",
        "haptic_coarse_um": f"{haptic_rows[0]['s_inf_um']:.2f}",
        "haptic_med_um": f"{haptic_rows[1]['s_inf_um']:.2f}",
        "haptic_fine_um": f"{haptic_rows[2]['s_inf_um']:.2f}",
        "haptic_u_inst_fine_um": f"{haptic_rows[2]['u_inst_um']:.2f}",
        "haptic_u_relax_fine_um": f"{haptic_rows[2]['u_relax_um']:.2f}",
        "haptic_extrap_um": f"{gci_haptic['f_extrap']:.2f}",
        "haptic_obs_order": f"{gci_haptic['observed_order']:.2f}",
        "haptic_asym_ratio": f"{gci_haptic['asymptotic_ratio']:.4f}",
        "haptic_gci_fine_pct": f"{gci_haptic['gci_fine_rel'] * 100:.3f}",
        "haptic_gci_med_pct": f"{gci_haptic['gci_med_rel'] * 100:.3f}",
        "haptic_rf_err_pct": f"{haptic_max_rf_err * 100:.5f}",
        "gullstrand_max_err_D": f"{w['max_gullstrand_err_D']:.2e}",
        "gullstrand_norm_300_D": f"{norm_300['df_in_air_jax_abcd_D']:.3f}",
        "gullstrand_steep_300_D": f"{steep_300['df_in_air_jax_abcd_D']:.3f}",
        "gullstrand_on_eye_norm_300_D": f"{norm_300['df_on_eye_interface_jax_D']:.3f}",
        "gullstrand_on_eye_steep_300_D": f"{steep_300['df_on_eye_interface_jax_D']:.3f}",
        "checks": checks,
        "haptic_rows": haptic_rows,
        "gci_haptic": gci_haptic,
        "gci_monod": gci_monod,
        "window_curves": w["window_curves"],
        "o2_sweep": w["o2_sweep"],
        "gullstrand_cases": w["gullstrand_cases"],
    }
    (out_dir / "results.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return results


if __name__ == "__main__":
    exp_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/opt/formalgen-optics/workspace/projects/p03/expected.json")
    out_path = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("/opt/formalgen-optics/workspace/projects/p03/evidence")
    res = run_p03_study(exp_path, out_path)
    print("P03_STUDY_OK", json.dumps({k: v for k, v in res.items() if isinstance(v, (int, float, str))}))
