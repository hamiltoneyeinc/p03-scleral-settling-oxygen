#!/usr/bin/env python3
"""Generate the two figures of paper/paper.typ as pure vector PDFs (pass --png for 300-DPI PNG copies).

Run from the repository root: python3 paper/make_figures.py

check_receipts() first recomputes the settling endpoints, vault floors, oxygen ceilings, linear oxygen
model, convergence indices, and tear-slab optics from the stated formulas and the stored solver output.
It stops the run if any value disagrees with evidence/results.json. No finite-element or finite-volume
solve is repeated. The public receipts do not store the settling trajectory, so Figure 1 draws it from
the closed forms. Figures are drawn at their placed width, so font sizes print at true size.
"""
import importlib.util
import json
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib.lines import Line2D

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"


def load_gci_three_mesh():
    """Load convergence.py by path, because the public tree has no fgo package initializers."""
    path = ROOT / "fgo" / "ocularfe" / "convergence.py"
    spec = importlib.util.spec_from_file_location("p03_convergence", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.gci_three_mesh


gci_three_mesh = load_gci_three_mesh()
results = json.loads((ROOT / "evidence" / "results.json").read_text(encoding="utf-8"))
frozen = json.loads((ROOT / "evidence" / "expected.json").read_text(encoding="utf-8"))["frozen_parameters"]
sweep = results["o2_sweep"]

WIDTH = 6.80  # placed width in inches (letter page, 0.85 in side margins)

# Frozen study inputs (evidence/expected.json)
HORIZON_S = frozen["wear_horizon_s"]
H0_M = frozen["h0_baseline_m"]
KAPPA = frozen["kappa_baseline_inv_m2_s"]
S_INF_M = frozen["s_inf_baseline_m"]
TAU_S = frozen["tau_baseline_s"]
V_MIN_M = frozen["v_min_clearance_m"]
DK_TEAR = frozen["dk_tear_barrer"]
R_CORNEA = frozen["R_cornea_cm_per_barrer"]
P_OPEN, P_CLOSED = frozen["p_ext_open_mmHg"], frozen["p_ext_closed_mmHg"]
P_AQ, P_STAR = frozen["p_aq_mmHg"], frozen["p_star_holden_mertz_mmHg"]
N_TEAR = frozen["n_tear"]

# Study inputs set in sim/run_p03_study.py and sim/p03_sandbox_worker.py
KAPPA_LOW = 1.0  # film drainage of the creep-dominated case (1/(m^2 s))
N_LENS, N_CORNEA = 1.43, 1.376
VAULT_START_UM = 400.0
CORNEAS = {  # back-surface radius, corneal radius (mm)
    "normal_cornea": (7.80, 7.80),
    "steep_keratoconus": (6.50, 6.20),
    "oblate_post_graft": (8.60, 8.80),
}

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
GREEN = "#009E73"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"
PURPLE = "#CC79A7"

REGIMES = {  # lens thickness (um), lens Dk (Barrer), outer tension (mmHg), legend label, style
    "thin_highdk_open": (250, 160, P_OPEN, "Open, 250 µm, Dk 160", dict(color=BLUE, marker="o")),
    "std_open": (350, 120, P_OPEN, "Open, 350 µm, Dk 120", dict(color=GREEN, marker="s")),
    "thick_lowdk_open": (450, 100, P_OPEN, "Open, 450 µm, Dk 100", dict(color=VERMILLION, marker="^")),
    "std_closed": (350, 150, P_CLOSED, "Closed, 350 µm, Dk 150", dict(color=PURPLE, marker="D")),
}
LENS_STYLE = {
    250: dict(color=BLUE, marker="o"),
    350: dict(color=GREEN, marker="s"),
    450: dict(color=VERMILLION, marker="^"),
}
MARK = dict(markersize=4.0, markeredgecolor=BLACK, markeredgewidth=0.4)
LEGEND = dict(frameon=True, facecolor="white", edgecolor="none", framealpha=1.0, fancybox=False, handlelength=2.0,
              handletextpad=0.5, labelspacing=0.25, borderpad=0.2, borderaxespad=0.2)
MASK = dict(facecolor="white", edgecolor="none", pad=1.0)

# Stop if Liberation Sans is missing instead of silently substituting another font.
font_manager.findfont("Liberation Sans", fallback_to_default=False)
plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans"],
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 6,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition, message):
    if not condition:
        raise ValueError(f"Receipt check failed: {message}")


def require_close(computed, stored_value, message, rel_tol=1e-9, abs_tol=1e-9):
    require(math.isclose(computed, stored_value, rel_tol=rel_tol, abs_tol=abs_tol),
            f"{message}: computed {computed}, stored {stored_value}")


def gate_value(check_id):
    hits = [check["value"] for check in results["checks"] if check["check_id"] == check_id]
    require(len(hits) == 1, f"one gate named {check_id}")
    return hits[0]


def film_gap_um(t_s):
    return 1e6 * H0_M / np.sqrt(1.0 + 2.0 * KAPPA * H0_M**2 * t_s)


def creep_um(t_s, s_inf_um=1e6 * S_INF_M):
    return s_inf_um * (1.0 - np.exp(-t_s / TAU_S))


def vault_floor_um(kappa, s_inf_um):
    """Smallest initial vault that still clears the floor at the end of wear."""
    target = V_MIN_M + 1e-6 * creep_um(HORIZON_S, s_inf_um)
    radicand = 1.0 - 2.0 * kappa * HORIZON_S * target**2
    require(radicand > 0, "a finite initial vault reaches the clearance floor")
    return 1e6 * target / math.sqrt(radicand)


def ceiling_um(thickness_um, dk_lens):
    """Largest initial vault that meets the oxygen floor under the zero-base linear model."""
    budget = R_CORNEA * (P_OPEN - P_STAR) / P_STAR
    return 1e4 * DK_TEAR * (budget - 1e-4 * thickness_um / dk_lens)


def check_windows():
    heavy = vault_floor_um(KAPPA, 1e6 * S_INF_M)
    creep = vault_floor_um(KAPPA_LOW, results["haptic_rows"][2]["s_inf_um"])
    require(set(results["window_curves"]) == {str(t) for t in LENS_STYLE}, "three lens thicknesses")
    for thickness, rows in results["window_curves"].items():
        for row in rows:
            ceiling, label = ceiling_um(int(thickness), row["dk_L"]), f"window {thickness} µm, Dk {row['dk_L']}"
            require_close(ceiling, row["h0_max_um"], f"{label} ceiling")
            require_close(heavy, row["h0_min_um"], f"{label} floor")
            require_close(ceiling - heavy, row["window_width_um"], f"{label} width")
            require(row["feasible"] == (ceiling >= heavy), f"{label} feasibility")
    h_end, s_end = float(film_gap_um(HORIZON_S)), float(creep_um(HORIZON_S))
    return {
        "baseline_final_h_um": f"{h_end:.1f}",
        "baseline_final_s_um": f"{s_end:.1f}",
        "baseline_final_v_um": f"{h_end - s_end:.1f}",
        "h0_min_um": f"{heavy:.1f}",
        "h0_min_ccx_um": f"{creep:.1f}",
        "win_250_160_max_um": f"{ceiling_um(250, 160):.1f}",
        "win_250_160_width_um": f"{ceiling_um(250, 160) - heavy:.1f}",
        "win_250_160_ccx_width_um": f"{ceiling_um(250, 160) - creep:.1f}",
        "win_450_100_max_um": f"{ceiling_um(450, 100):.1f}",
        "win_450_100_width_um": f"{ceiling_um(450, 100) - heavy:.1f}",
    }


def check_oxygen():
    matched, complete = [], []
    for regime, (thickness, dk_lens, p_ext, _, _) in REGIMES.items():
        require([row["vault_um"] for row in sweep[regime]] == list(range(50, 501, 50)), f"{regime} vault grid")
        for row in sweep[regime]:
            label = f"{regime} at {row['vault_um']:.0f} µm"
            resistance = 1e-4 * thickness / dk_lens + 1e-4 * row["vault_um"] / DK_TEAR
            share = R_CORNEA / (resistance + R_CORNEA)
            require_close(p_ext * share, row["linear_p_surf_mmHg"], f"{label} zero-base linear")
            require_close(P_AQ + (p_ext - P_AQ) * share, row["linear_matched_p_surf_mmHg"], f"{label} matched linear")
            require_close(0.01 / resistance, row["dk_t_eff_units"], f"{label} transmissibility")
            # Barrer mmHg/cm to uL/(cm^2 h): 1e-11 * 3600 * 1000
            require_close(3.6e-5 * (p_ext - row["monod_p_surf_mmHg"]) / resistance, row["flux_uL_cm2_h"],
                          f"{label} flux", rel_tol=1e-6)
            surface = row["monod_p_surf_mmHg"]
            matched.append((abs(surface - row["linear_matched_p_surf_mmHg"]), regime, row["vault_um"]))
            complete.append((abs(surface - row["linear_p_surf_mmHg"]), regime, row["vault_um"]))
    at_300 = {regime: rows[5] for regime, rows in sweep.items()}
    top_matched, top_complete = max(matched), max(complete)
    require_close(top_matched[0], gate_value("monod_vs_linear_matched_divergence"), "matched divergence gate")
    texts = {}
    for name, (value, regime, vault) in (("matched", top_matched), ("complete", top_complete)):
        texts[f"max_{name}_div_mmHg"] = f"{value:.1f}"
        texts[f"max_{name}_div_regime"] = regime
        texts[f"max_{name}_div_vault_um"] = f"{vault:.0f}"
    return {
        **texts,
        "monod_open_std_300_mmHg": f"{at_300['std_open']['monod_p_surf_mmHg']:.1f}",
        "monod_open_thin_300_mmHg": f"{at_300['thin_highdk_open']['monod_p_surf_mmHg']:.1f}",
        "linear_matched_open_std_300_mmHg": f"{at_300['std_open']['linear_matched_p_surf_mmHg']:.1f}",
        "linear_open_std_300_mmHg": f"{at_300['std_open']['linear_p_surf_mmHg']:.1f}",
        "monod_closed_300_surf_mmHg": f"{at_300['std_closed']['monod_p_surf_mmHg']:.1f}",
        "monod_closed_300_min_mmHg": f"{at_300['std_closed']['monod_p_min_cornea_mmHg']:.2f}",
        "monod_closed_min_med_mmHg": f"{at_300['std_closed']['monod_p_min_cornea_mmHg']:.4f}",
        "linear_matched_closed_300_surf_mmHg": f"{at_300['std_closed']['linear_matched_p_surf_mmHg']:.1f}",
        "linear_closed_300_surf_mmHg": f"{at_300['std_closed']['linear_p_surf_mmHg']:.1f}",
    }


def check_convergence():
    fresh = {}
    for name in ("haptic", "monod"):
        saved = results[f"gci_{name}"]
        fresh[name] = gci_three_mesh(saved["f_coarse"], saved["f_medium"], saved["f_fine"], r21=2.0, r32=2.0)
        require(fresh[name]["status"] == saved["status"] == "converged", f"{name} convergence status")
        for key, value in saved.items():
            if isinstance(value, float):
                require_close(fresh[name][key], value, f"gci_{name}.{key}")
    for row, key in zip(results["haptic_rows"], ("f_coarse", "f_medium", "f_fine")):
        require_close(row["u_relax_um"] - row["u_inst_um"], row["s_inf_um"], f"haptic mesh {row['mesh']}")
        require_close(row["s_inf_um"], fresh["haptic"][key], f"haptic {key}")
    require_close(sweep["std_open"][5]["monod_p_surf_mmHg"], fresh["monod"]["f_medium"], "sweep uses the 80-cell grid")
    haptic, monod, finest = fresh["haptic"], fresh["monod"], results["haptic_rows"][2]
    return {
        "haptic_coarse_um": f"{haptic['f_coarse']:.2f}",
        "haptic_med_um": f"{haptic['f_medium']:.2f}",
        "haptic_fine_um": f"{haptic['f_fine']:.2f}",
        "haptic_extrap_um": f"{haptic['f_extrap']:.2f}",
        "haptic_obs_order": f"{haptic['observed_order']:.2f}",
        "haptic_asym_ratio": f"{haptic['asymptotic_ratio']:.4f}",
        "haptic_gci_fine_pct": f"{100 * haptic['gci_fine_rel']:.3f}",
        "haptic_gci_med_pct": f"{100 * haptic['gci_med_rel']:.3f}",
        "haptic_u_inst_fine_um": f"{finest['u_inst_um']:.2f}",
        "haptic_u_relax_fine_um": f"{finest['u_relax_um']:.2f}",
        "monod_coarse_mmHg": f"{monod['f_coarse']:.4f}",
        "monod_med_mmHg": f"{monod['f_medium']:.4f}",
        "monod_fine_mmHg": f"{monod['f_fine']:.4f}",
        "monod_extrap_mmHg": f"{monod['f_extrap']:.4f}",
        "monod_obs_order": f"{monod['observed_order']:.2f}",
        "monod_asym_ratio": f"{monod['asymptotic_ratio']:.4f}",
        "monod_gci_fine_pct": f"{100 * monod['gci_fine_rel']:.4f}",
        "monod_gci_med_pct": f"{100 * monod['gci_med_rel']:.4f}",
    }


def check_optics():
    shifts = {}
    for row in results["gullstrand_cases"]:
        back, cornea = (1e-3 * radius for radius in CORNEAS[row["case"]])
        change = -1e-6 * row["dv_um"]  # the vault falls from VAULT_START_UM
        require(0 < row["dv_um"] < VAULT_START_UM, "settling stays below the starting vault")
        in_air = -(change / N_TEAR) * ((N_TEAR - 1.0) / back) * ((1.0 - N_TEAR) / cornea)
        on_eye = -(change / N_TEAR) * ((N_TEAR - N_LENS) / back) * ((N_CORNEA - N_TEAR) / cornea)
        label = f"{row['case']} at {row['dv_um']:.0f} µm"
        require_close(in_air, row["df_in_air_lean_D"], f"{label} in air")
        require_close(in_air, row["df_in_air_jax_abcd_D"], f"{label} in air, ABCD")
        require_close(on_eye, row["df_on_eye_interface_jax_D"], f"{label} on eye")
        shifts[row["case"], row["dv_um"]] = (in_air, on_eye)
    require(len(shifts) == 9, "nine optical cases")
    normal, steep = shifts["normal_cornea", 300.0], shifts["steep_keratoconus", 300.0]
    return {
        "gullstrand_norm_300_D": f"{normal[0]:.3f}",
        "gullstrand_on_eye_norm_300_D": f"{normal[1]:.3f}",
        "gullstrand_steep_300_D": f"{steep[0]:.3f}",
        "gullstrand_on_eye_steep_300_D": f"{steep[1]:.3f}",
        "gullstrand_max_err_D": f"{max(row['abs_err_D'] for row in results['gullstrand_cases']):.2e}",
    }


def check_gates():
    """Headline error strings must match the stored gate values. This compares records only."""
    require(len(results["checks"]) == 14, "fourteen numerical gates")
    require(all(check["passed"] for check in results["checks"]), "all numerical gates passed")
    return {
        "rk4_800_max_err_um": f"{1e6 * gate_value('jax_rk4_settling_accuracy'):.2e}",
        "rk4_ratio_400_800": f"{gate_value('jax_rk4_4th_order_ratio'):.2f}",
        "scipy_max_err_um": f"{1e6 * gate_value('scipy_dop853_cross_check'):.2e}",
        "fv_linear_flux_imbalance": f"{gate_value('fv_linear_flux_conservation'):.2e}",
        "fv_monod_flux_imbalance": f"{gate_value('fv_monod_flux_conservation'):.2e}",
        "monod_closed_min_rel21_pct": f"{100 * gate_value('fv_monod_closed_min_rel21'):.3f}",
    }


def check_receipts():
    """Stop unless the formulas and stored solver output reproduce every headline value below."""
    texts = {**check_windows(), **check_oxygen(), **check_convergence(), **check_optics(), **check_gates()}
    for key, text in texts.items():
        require(text == results[key], f"{key}: computed {text}, stored {results[key]}")
    print(f"Receipts agree: {len(texts)} headline values")


def add_axes_inches(fig, left, bottom, width, height):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax):
    ax.grid(linestyle="--", linewidth=0.5, color=GRID, alpha=0.3)


def reference_line(ax, value, label, style):
    """Draw a horizontal reference with its label just outside the right edge of the axes."""
    ax.axhline(value, linestyle=style, linewidth=0.9, color=BLACK, zorder=2)
    ax.annotate(label, (1, value), xycoords=("axes fraction", "data"), xytext=(4, 0), textcoords="offset points",
                ha="left", va="center", annotation_clip=False)


def save(fig, name, write_png=False):
    """Write the vector PDF embedded in the paper (and optionally a 300-DPI PNG)."""
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    if write_png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {pdf_path.relative_to(ROOT)} and {png_path.relative_to(ROOT)}")
    else:
        print(f"Generated {pdf_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_settling_window():
    fig = plt.figure(figsize=(WIDTH, 3.05))

    # (a) Baseline settling over the wear day, from the closed forms checked above
    ax = add_axes_inches(fig, 0.55, 0.48, 2.35, 2.25)
    hours = np.linspace(0.0, HORIZON_S / 3600.0, 241)
    gap, creep = film_gap_um(3600.0 * hours), creep_um(3600.0 * hours)
    ax.plot(hours, gap, color=BLUE, linestyle="--", linewidth=1.5, zorder=3, label="Film gap h")
    ax.plot(hours, creep, color=ORANGE, linestyle="-.", linewidth=1.5, zorder=3, label="Creep s")
    ax.plot(hours, gap - creep, color=BLACK, linewidth=1.8, zorder=4, label="Vault v = h − s")
    reference_line(ax, 1e6 * V_MIN_M, f"{1e6 * V_MIN_M:.0f} µm", ":")
    ax.set_xlim(0, 8)
    ax.set_xticks([0, 2, 4, 6, 8])
    ax.set_ylim(0, 450)
    ax.set_yticks([0, 100, 200, 300, 400])
    ax.set_xlabel("Wear time (h)")
    ax.set_ylabel("Thickness (µm)")
    ax.set_title("(a) Baseline settling")
    add_grid(ax)
    ax.legend(loc="upper right", **LEGEND)

    # (b) Linear-model oxygen ceiling against lens permeability, with both vault floors (full precision)
    ax = add_axes_inches(fig, 4.00, 0.48, 1.90, 2.25)
    heavy = vault_floor_um(KAPPA, 1e6 * S_INF_M)
    creep_floor = vault_floor_um(KAPPA_LOW, results["haptic_rows"][2]["s_inf_um"])
    budget = R_CORNEA * (P_OPEN - P_STAR) / P_STAR
    crossing = 1e-4 * 250 / (budget - 1e-4 * creep_floor / DK_TEAR)  # Dk at which the thin lens meets the creep floor
    dk_open = np.linspace(crossing, 180.0, 121)
    ax.fill_between(dk_open, creep_floor, ceiling_um(250, dk_open), color=GREEN, alpha=0.25, linewidth=0, zorder=1.5,
                    label="250 µm, mostly creep")
    dk_grid = np.linspace(80.0, 180.0, 201)
    for thickness, style in LENS_STYLE.items():
        rows = results["window_curves"][str(thickness)]
        ax.plot(dk_grid, ceiling_um(thickness, dk_grid), color=style["color"], linewidth=1.5, zorder=3)
        ax.plot([row["dk_L"] for row in rows], [row["h0_max_um"] for row in rows], linestyle="none", zorder=4,
                clip_on=False, **style, **MARK)
    reference_line(ax, heavy, f"Heavy settling\n{heavy:.1f} µm", "--")
    reference_line(ax, creep_floor, f"Mostly creep\n{creep_floor:.1f} µm", ":")
    ax.set_xlim(80, 180)
    ax.set_xticks([80, 100, 120, 140, 160, 180])
    ax.set_ylim(-200, 350)
    ax.set_yticks([-200, -100, 0, 100, 200, 300])
    ax.set_xlabel("Lens Dk (Barrer)")
    ax.set_ylabel("Initial vault (µm)")
    ax.set_title("(b) Linear oxygen ceiling")
    add_grid(ax)
    handles = [Line2D([], [], linewidth=1.5, label=f"{thickness} µm lens", **style, **MARK)
               for thickness, style in LENS_STYLE.items()]
    handles.append(ax.get_legend_handles_labels()[0][0])
    ax.legend(handles=handles, loc="lower right", **LEGEND)
    save(fig, "fig1_settling_window", write_png="--png" in sys.argv)


def fig2_oxygen_convergence():
    fig = plt.figure(figsize=(WIDTH, 3.35))

    # (a) Monod against matched-posterior linear uptake
    ax = add_axes_inches(fig, 0.55, 0.48, 2.65, 2.55)
    handles = []
    for regime, (_, _, _, label, style) in REGIMES.items():
        vault = [row["vault_um"] for row in sweep[regime]]
        ax.plot(vault, [row["monod_p_surf_mmHg"] for row in sweep[regime]], linewidth=1.5, zorder=4, **style, **MARK)
        ax.plot(vault, [row["linear_matched_p_surf_mmHg"] for row in sweep[regime]], color=style["color"],
                linestyle="--", linewidth=1.2, zorder=3)
        handles.append(Line2D([], [], linewidth=1.5, label=label, **style, **MARK))
    handles.append(Line2D([], [], color=BLACK, linewidth=1.5, label="Spatial Monod"))
    handles.append(Line2D([], [], color=BLACK, linewidth=1.2, linestyle="--", label="Lumped linear"))
    reference_line(ax, P_STAR, f"{P_STAR:.0f} mmHg", ":")
    ax.set_xlim(25, 525)
    ax.set_xticks([100, 200, 300, 400, 500])
    ax.set_ylim(0, 220)
    ax.set_yticks([0, 50, 100, 150, 200])
    ax.set_xlabel("Tear vault (µm)")
    ax.set_ylabel("Surface oxygen tension (mmHg)")
    ax.set_title("(a) Spatial Monod vs. lumped linear")
    add_grid(ax)
    ax.legend(handles=handles, loc="upper right", **LEGEND)

    # (b) Relative distance to the Richardson extrapolate on three uniformly refined grids
    ax = add_axes_inches(fig, 4.55, 0.48, 2.10, 2.55)
    for name, label, height, style in (
        ("haptic", "Haptic creep", 6.0, dict(color=BLUE, marker="o")),
        ("monod", "Monod surface tension", 0.012, dict(color=VERMILLION, marker="s")),
    ):
        saved = results[f"gci_{name}"]
        error = [100 * abs(saved[key] - saved["f_extrap"]) / saved["f_extrap"]
                 for key in ("f_coarse", "f_medium", "f_fine")]
        ax.plot(range(3), error, linewidth=1.5, zorder=4, **style, **MARK)
        ax.text(2.2, height, f"{label}\norder {results[f'{name}_obs_order']}", ha="right", va="center",
                color=style["color"], bbox=MASK, zorder=2.5)
    ax.set_yscale("log")
    ax.set_xlim(-0.25, 2.25)
    ax.set_xticks(range(3), ["Coarse", "Medium", "Fine"])
    ax.set_ylim(5e-5, 20)
    ax.set_yticks([1e-4, 1e-3, 1e-2, 1e-1, 1, 10], ["0.0001", "0.001", "0.01", "0.1", "1", "10"])
    ax.minorticks_off()
    ax.set_xlabel("Grid level (refinement ratio 2)")
    ax.set_ylabel("Distance to extrapolate (%)")
    ax.set_title("(b) Three-grid convergence")
    add_grid(ax)
    save(fig, "fig2_oxygen_convergence", write_png="--png" in sys.argv)


if __name__ == "__main__":
    check_receipts()
    fig1_settling_window()
    fig2_oxygen_convergence()
