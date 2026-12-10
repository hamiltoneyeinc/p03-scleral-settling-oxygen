"""Sandboxed JAX + SciPy + 1D Conservative FV Oxygen worker for Project P03.

Executed strictly inside /opt/formalgen-optics/bin/sandbox-sim.sh (--unshare-net, RO /in, RW /out).
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import jax
jax.config.update("jax_enable_x64", True)
import jax.numpy as jnp
import numpy as np

from fgo.dyn import conj_settle_exact, integrate_settling_jax_rk4, integrate_settling_scipy, stefan_gap_exact, vault_exact
from fgo.jaxoptics import abcd_thick_tear_power
from fgo.ocularfe.convergence import gci_three_mesh
from fgo.transport import series_resistance_model, solve_oxygen_fv_1d


def abcd_on_eye_tear_interface_power(
    r_bozr_m: float,
    r_cornea_m: float,
    vault_m: float,
    n_lens: float = 1.43,
    n_tear: float = 1.336,
    n_cornea: float = 1.376,
) -> float:
    """Independent float64 JAX 2x2 ABCD optical-invariant power of the on-eye GP-back -> tear -> cornea interface."""
    nl = jnp.float64(n_lens)
    nt = jnp.float64(n_tear)
    nc = jnp.float64(n_cornea)
    F1 = (nt - nl) / jnp.float64(r_bozr_m)
    F2 = (nc - nt) / jnp.float64(r_cornea_m)
    R1 = jnp.array([[1.0, 0.0], [-F1, 1.0]], dtype=jnp.float64)
    T12 = jnp.array([[1.0, jnp.float64(vault_m) / nt], [0.0, 1.0]], dtype=jnp.float64)
    R2 = jnp.array([[1.0, 0.0], [-F2, 1.0]], dtype=jnp.float64)
    M = R2 @ T12 @ R1
    return float(-M[1, 0])


def run_worker(expected_path: Path, out_json: Path) -> None:
    expected = json.loads(expected_path.read_text(encoding="utf-8"))
    fp = expected["frozen_parameters"]
    T = fp["wear_horizon_s"]
    h0 = fp["h0_baseline_m"]
    kappa = fp["kappa_baseline_inv_m2_s"]
    s_inf = fp["s_inf_baseline_m"]
    tau = fp["tau_baseline_s"]
    v_min = fp["v_min_clearance_m"]
    dk_t = fp["dk_tear_barrer"]
    dk_c = fp["dk_cornea_barrer"]
    t_c = fp["t_cornea_cm"]
    p_open = fp["p_ext_open_mmHg"]
    p_closed = fp["p_ext_closed_mmHg"]
    p_aq = fp["p_aq_mmHg"]
    k_m = fp["k_m_mmHg"]
    q_max = fp["q_max_scaled"]
    R_c = fp["R_cornea_cm_per_barrer"]
    p_star = fp["p_star_holden_mertz_mmHg"]
    n_tear = fp["n_tear"]

    # 1. Settling ODE Verification: JAX float64 RK4 (3 step sizes N=200, 400, 800) + SciPy DOP853
    # Compute direct vault error max|v_num - v_exact| (not componentwise proxy!)
    rk4_runs = {}
    for N in (200, 400, 800):
        r = integrate_settling_jax_rk4(h0, kappa, s_inf, tau, T, N)
        v_ex = np.array([vault_exact(h0, kappa, s_inf, tau, float(t)) for t in r["t"]])
        direct_v_err = float(np.max(np.abs(r["v"] - v_ex)))
        rk4_runs[str(N)] = {
            "n_steps": N,
            "max_h_err_m": r["max_h_err"],
            "max_s_err_m": r["max_s_err"],
            "max_v_err_m": direct_v_err,
            "final_h_um": r["final_h"] * 1e6,
            "final_s_um": r["final_s"] * 1e6,
            "final_v_um": r["final_v"] * 1e6,
        }
    rk4_ratio_200_400 = rk4_runs["200"]["max_h_err_m"] / max(rk4_runs["400"]["max_h_err_m"], 1e-30)
    rk4_ratio_400_800 = rk4_runs["400"]["max_h_err_m"] / max(rk4_runs["800"]["max_h_err_m"], 1e-30)

    sci = integrate_settling_scipy(h0, kappa, s_inf, tau, T, n_eval=201)
    v_ex_sci = np.array([vault_exact(h0, kappa, s_inf, tau, float(t)) for t in sci["t"]])
    scipy_max_err_m = float(np.max(np.abs(sci["v"] - v_ex_sci)))

    ts_fig = np.linspace(0.0, T, 65)
    traj_fig = {
        "t_hours": [float(t / 3600.0) for t in ts_fig],
        "h_um": [stefan_gap_exact(h0, kappa, float(t)) * 1e6 for t in ts_fig],
        "s_um": [conj_settle_exact(s_inf, tau, float(t)) * 1e6 for t in ts_fig],
        "v_um": [vault_exact(h0, kappa, s_inf, tau, float(t)) * 1e6 for t in ts_fig],
    }

    # 2. 1D Conservative FV Oxygen Verification: Linear Robin vs Lean + 3-Grid Monod (Open Surface + Closed Interior Min)
    tL_base_cm = 0.035  # 350 um
    dkL_base = 120.0    # 120 Barrer
    v_base_cm = 0.030   # 300 um

    ana_lin = series_resistance_model(tL_base_cm, dkL_base, v_base_cm, dk_t, R_c, p_ext_mmHg=p_open, p_base_mmHg=0.0)
    fv_lin = solve_oxygen_fv_1d(
        tL_base_cm, dkL_base, v_base_cm, dk_t,
        t_cornea_cm=t_c, dk_cornea=dk_c, p_ext_mmHg=p_open, p_aq_mmHg=0.0,
        mode="linear_uptake_boundary", R_cornea=R_c, n_cells_per_layer=80,
    )
    fv_lin_rel_err = abs(fv_lin["p_surface_mmHg"] - ana_lin["p_surface_mmHg"]) / ana_lin["p_surface_mmHg"]
    fv_lin_flux_imb = float(fv_lin["flux_imbalance_rel"])

    # 3-grid Monod refinement (N = 40, 80, 160 cells/layer, exact r21 = r32 = 2.0):
    # (a) Open-eye baseline anterior surface p_s, AND (b) Closed-eye (350 um, Dk 150, v=300 um) interior minimum!
    monod_grids = []
    monod_closed_grids = []
    for nc in (40, 80, 160):
        fm = solve_oxygen_fv_1d(
            tL_base_cm, dkL_base, v_base_cm, dk_t,
            t_cornea_cm=t_c, dk_cornea=dk_c, p_ext_mmHg=p_open, p_aq_mmHg=p_aq,
            mode="monod_cornea", q_max_scaled=q_max, k_m_mmHg=k_m, n_cells_per_layer=nc,
        )
        monod_grids.append({
            "n_cells_per_layer": nc,
            "p_surface_mmHg": float(fm["p_surface_mmHg"]),
            "p_min_cornea_mmHg": float(fm["p_min_cornea_mmHg"]),
            "flux_anterior": float(fm["flux_anterior"]),
            "flux_imbalance_rel": float(fm["flux_imbalance_rel"]),
        })
        fc = solve_oxygen_fv_1d(
            0.035, 150.0, 0.030, dk_t,
            t_cornea_cm=t_c, dk_cornea=dk_c, p_ext_mmHg=p_closed, p_aq_mmHg=p_aq,
            mode="monod_cornea", q_max_scaled=q_max, k_m_mmHg=k_m, n_cells_per_layer=nc,
        )
        monod_closed_grids.append({
            "n_cells_per_layer": nc,
            "p_surface_mmHg": float(fc["p_surface_mmHg"]),
            "p_min_cornea_mmHg": float(fc["p_min_cornea_mmHg"]),
            "flux_imbalance_rel": float(fc["flux_imbalance_rel"]),
        })
    gci_monod = gci_three_mesh(
        monod_grids[0]["p_surface_mmHg"],
        monod_grids[1]["p_surface_mmHg"],
        monod_grids[2]["p_surface_mmHg"],
        r21=2.0,
        r32=2.0,
    )
    closed_min_rel21 = abs(monod_closed_grids[1]["p_min_cornea_mmHg"] - monod_closed_grids[2]["p_min_cornea_mmHg"]) / max(abs(monod_closed_grids[2]["p_min_cornea_mmHg"]), 1e-12)

    # Vault sweep (50..500 um) comparing:
    # (1) 1D FV nonlinear Monod (p_aq = 24.1 mmHg)
    # (2) Matched-posterior linear uptake (p_b = 24.1 mmHg, R_c = 4.0e-4 cm/Barrer) -> isolates uptake-law effect!
    # (3) Complete Holden-Mertz zero-base linear model (p_b = 0 mmHg, R_c = 4.0e-4 cm/Barrer)
    vaults_um = [50, 100, 150, 200, 250, 300, 350, 400, 450, 500]
    regimes = [
        ("thin_highdk_open", 0.025, 160.0, p_open, "Thin High-Dk (250 µm, Dk 160, open)"),
        ("std_open", 0.035, 120.0, p_open, "Standard (350 µm, Dk 120, open)"),
        ("thick_lowdk_open", 0.045, 100.0, p_open, "Thick Low-Dk (450 µm, Dk 100, open)"),
        ("std_closed", 0.035, 150.0, p_closed, "Closed Eye (350 µm, Dk 150, 55 mmHg)"),
    ]
    o2_sweep: dict[str, list[dict[str, float]]] = {}
    max_matched_div = 0.0
    max_matched_detail = {}
    max_complete_div = 0.0
    max_complete_detail = {}
    for key, tL_cm, dkL, p_ext, _lbl in regimes:
        rows = []
        for v_um in vaults_um:
            v_cm = v_um * 1e-4
            lin_zero = series_resistance_model(tL_cm, dkL, v_cm, dk_t, R_c, p_ext_mmHg=p_ext, p_base_mmHg=0.0)
            lin_matched = series_resistance_model(tL_cm, dkL, v_cm, dk_t, R_c, p_ext_mmHg=p_ext, p_base_mmHg=p_aq)
            mon = solve_oxygen_fv_1d(
                tL_cm, dkL, v_cm, dk_t,
                t_cornea_cm=t_c, dk_cornea=dk_c, p_ext_mmHg=p_ext, p_aq_mmHg=p_aq,
                mode="monod_cornea", q_max_scaled=q_max, k_m_mmHg=k_m, n_cells_per_layer=80,
            )
            diff_matched = abs(float(mon["p_surface_mmHg"]) - float(lin_matched["p_surface_mmHg"]))
            diff_complete = abs(float(mon["p_surface_mmHg"]) - float(lin_zero["p_surface_mmHg"]))
            if diff_matched > max_matched_div:
                max_matched_div = diff_matched
                max_matched_detail = {
                    "regime": key,
                    "vault_um": v_um,
                    "linear_matched_p_surf_mmHg": float(lin_matched["p_surface_mmHg"]),
                    "monod_p_surf_mmHg": float(mon["p_surface_mmHg"]),
                    "divergence_mmHg": diff_matched,
                }
            if diff_complete > max_complete_div:
                max_complete_div = diff_complete
                max_complete_detail = {
                    "regime": key,
                    "vault_um": v_um,
                    "linear_zero_p_surf_mmHg": float(lin_zero["p_surface_mmHg"]),
                    "monod_p_surf_mmHg": float(mon["p_surface_mmHg"]),
                    "divergence_mmHg": diff_complete,
                }
            rows.append({
                "vault_um": float(v_um),
                "linear_p_surf_mmHg": float(lin_zero["p_surface_mmHg"]),
                "linear_matched_p_surf_mmHg": float(lin_matched["p_surface_mmHg"]),
                "monod_p_surf_mmHg": float(mon["p_surface_mmHg"]),
                "monod_p_min_cornea_mmHg": float(mon["p_min_cornea_mmHg"]),
                "dk_t_eff_units": float(lin_zero["T_eff"] / 100.0),
                "flux_uL_cm2_h": float(mon["flux_anterior"] * 3.6e-5),
            })
        o2_sweep[key] = rows

    # 3. Safe Initial-Vault Feasibility Window across (Dk_L, t_L) using Lean safe_vault_window_iff!
    s_T_base = conj_settle_exact(s_inf, tau, T)
    target_hT = v_min + s_T_base
    denom_sq = 1.0 - 2.0 * kappa * T * (target_hT ** 2)
    assert denom_sq > 0.0
    h0_min_m = target_hT / math.sqrt(denom_sq)
    h0_min_um = h0_min_m * 1e6

    Re_max_hm = R_c * (p_open - p_star) / p_star
    dk_grid = [80.0, 100.0, 120.0, 140.0, 160.0, 180.0]
    window_curves = {}
    for tL_um in (250, 350, 450):
        tL_cm = tL_um * 1e-4
        pts = []
        for dkL in dk_grid:
            v_max_cm = dk_t * (Re_max_hm - tL_cm / dkL)
            v_max_um = v_max_cm * 1e4
            pts.append({
                "dk_L": dkL,
                "tL_um": tL_um,
                "h0_min_um": h0_min_um,
                "h0_max_um": v_max_um,
                "window_width_um": v_max_um - h0_min_um,
                "feasible": v_max_um >= h0_min_um,
            })
        window_curves[str(tL_um)] = pts

    # 4. Independent JAX 2x2 ABCD: BOTH In-Air Gullstrand Tear-Slab Verification AND On-Eye Interface Contrast!
    gullstrand_cases = []
    max_gullstrand_err_D = 0.0
    for label, r_bozr_mm, r_cornea_mm in [
        ("normal_cornea", 7.80, 7.80),
        ("steep_keratoconus", 6.50, 6.20),
        ("oblate_post_graft", 8.60, 8.80),
    ]:
        F1_air = (n_tear - 1.0) / (r_bozr_mm * 1e-3)
        F2_air = (1.0 - n_tear) / (r_cornea_mm * 1e-3)
        for dv_um in (100.0, 200.0, 300.0):
            v1_m = 400e-6
            v2_m = (400.0 - dv_um) * 1e-6
            df_lean_air = -((v2_m - v1_m) / n_tear) * F1_air * F2_air
            df_jax_air = abcd_thick_tear_power(r_bozr_mm * 1e-3, r_cornea_mm * 1e-3, v2_m, n_tear) - abcd_thick_tear_power(r_bozr_mm * 1e-3, r_cornea_mm * 1e-3, v1_m, n_tear)
            df_jax_on_eye = abcd_on_eye_tear_interface_power(r_bozr_mm * 1e-3, r_cornea_mm * 1e-3, v2_m) - abcd_on_eye_tear_interface_power(r_bozr_mm * 1e-3, r_cornea_mm * 1e-3, v1_m)
            err = abs(df_jax_air - df_lean_air)
            max_gullstrand_err_D = max(max_gullstrand_err_D, err)
            gullstrand_cases.append({
                "case": label,
                "dv_um": dv_um,
                "df_in_air_lean_D": df_lean_air,
                "df_in_air_jax_abcd_D": df_jax_air,
                "df_on_eye_interface_jax_D": df_jax_on_eye,
                "abs_err_D": err,
            })

    payload = {
        "rk4_runs": rk4_runs,
        "rk4_ratio_200_400": rk4_ratio_200_400,
        "rk4_ratio_400_800": rk4_ratio_400_800,
        "scipy_max_err_m": scipy_max_err_m,
        "traj_fig": traj_fig,
        "fv_linear_ana_p_surf_mmHg": float(ana_lin["p_surface_mmHg"]),
        "fv_linear_num_p_surf_mmHg": float(fv_lin["p_surface_mmHg"]),
        "fv_linear_rel_err": fv_lin_rel_err,
        "fv_linear_flux_imbalance_rel": fv_lin_flux_imb,
        "monod_grids": monod_grids,
        "monod_closed_grids": monod_closed_grids,
        "closed_min_rel21": closed_min_rel21,
        "gci_monod": gci_monod,
        "o2_sweep": o2_sweep,
        "max_matched_monod_linear_div_mmHg": max_matched_div,
        "max_matched_div_detail": max_matched_detail,
        "max_complete_model_div_mmHg": max_complete_div,
        "max_complete_div_detail": max_complete_detail,
        "h0_min_um": h0_min_um,
        "s_T_base_um": s_T_base * 1e6,
        "window_curves": window_curves,
        "gullstrand_cases": gullstrand_cases,
        "max_gullstrand_err_D": max_gullstrand_err_D,
    }
    out_json.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    run_worker(Path(sys.argv[1]), Path(sys.argv[2]))
    print("P03_SANDBOX_WORKER_OK")
