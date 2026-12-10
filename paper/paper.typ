#import "opto_paper.typ": opto_paper, R

#let data = json("../evidence/results.json")

#show: opto_paper.with(
  title: "Formal Safe-Vault Window Laws for Scleral Contact Lenses: Coupled Settling Dynamics, Multi-Layer Oxygen Transport, and Nonlinear Monod Breakdown",
  header_title: "Safe-Vault Window Laws for Scleral Contact Lenses",
  subtitle: "Machine-Checked FormalGen Dynamical & Static Proofs Coupled with Sandboxed JAX, Finite-Volume, and CalculiX Simulations",
  authors: ("Christopher Hamilton, O.D.",),
  affiliations: ("Hamilton Eye, Brandon, Florida, USA", "christopherhamiltonresearch@gmail.com"),
  date: "December 9, 2026",
  keywords: (
    "scleral contact lenses",
    "post-lens tear reservoir",
    "settling dynamics",
    "corneal oxygenation",
    "Michaelis-Menten Monod kinetics",
    "FormalGen",
    "Lean 4",
    "CalculiX finite element",
  ),
  abstract: [
    Modern scleral contact lens fitting balances two opposing physical constraints across a wear day: initial post-lens tear vault $h_0$ must be tall enough to prevent apical corneal touch after hours of tear-film squeeze-out and conjunctival settling, yet shallow enough at insertion to avoid corneal hypoxia from the tear reservoir's own oxygen diffusion resistance. Unlike overnight orthokeratology (explicitly excluded here because post-removal refractive change arises from regional corneal epithelial remodeling), scleral settling and reservoir oxygen transport are directly observable by serial anterior-segment optical coherence tomography (OCT). Using unmodified upstream FormalGen (`84c9d2a5`, Lean 4.12.0 + Mathlib, zero `sorry`, standard Lean axioms only), we machine-check two coupled mathematical compositions: (1) a `continuous_chain` dynamical morphism (`Dyn.lean`; #R(data, "fg_dyn_theorems") theorems, #R(data, "fg_dyn_axioms_audited") audited declarations) proving exact nonlinear coordinate conjugacy $(h, s) mapsto (1/h^2, s_infinity - s)$ linearizing coupled Stefan squeeze-film ($dot(h) = -kappa h^3$) and Kelvin-Voigt conjunctival settling ($dot(s) = (s_infinity - s)/tau$), and (2) a `static_maps` composition (#R(data, "fg_o2_theorems") theorems, #R(data, "fg_o2_axioms_audited") declarations) encoding exact SI series oxygen resistance ($R_e = t_L/"Dk"_L + v/"Dk"_T$, flux $J = (p_e - p_b)/(R_e + R_c)$, surface tension $p_s = p_b + J R_c$) and Gullstrand thick tear-slab equivalent power ($F_"tear" = F_1 + F_2 - (v/n_T) F_1 F_2$). Companion Lean bridge modules (#R(data, "bridge_p03_theorems") theorems) import both proof artifacts, prove full `[0, T]` trajectory inclusion inside FormalGen's verified dynamical domain (including insertion $s(0) = 0$), and connect to #R(data, "core_p03_theorems") shared transport theorems proving the exact two-sided safe initial-vault window (`safe_vault_window_iff`) and its collapse threshold (`corollary_safe_vault_window_collapse`). Four independent sandboxed falsifiers verify the dynamics and expose simplified-model limits: JAX float64 RK4 (direct vault error #R(data, "rk4_800_max_err_um") µm, 4th-order ratio #R(data, "rk4_ratio_400_800")) and SciPy `DOP853` (#R(data, "scipy_max_err_um") µm); uniform $r = 2.0$ 3-mesh CalculiX `CAX8` elastic-endpoint difference for layered conjunctiva-over-sclera haptic indentation yielding viscoelastic creep $s_infinity =$ #R(data, "haptic_fine_um") µm (GCI #R(data, "haptic_gci_fine_pct")%, asymptotic ratio #R(data, "haptic_asym_ratio")); independent JAX 2×2 ABCD confirming in-air tear-slab Gullstrand shifts to #R(data, "gullstrand_max_err_D") D (#R(data, "gullstrand_steep_300_D") D in-air) while showing that index-matched on-eye GP/tear/cornea interfaces reduce the two-interface settling shift to #R(data, "gullstrand_on_eye_steep_300_D") D; and a 3-grid 1D conservative finite-volume solver comparing saturating nonlinear Monod corneal metabolism (open-eye surface GCI #R(data, "monod_gci_fine_pct")%) against matched-posterior linear uptake ($p_b = 24.1$ mmHg), exposing up to #R(data, "max_matched_div_mmHg") mmHg pure uptake-law divergence (#R(data, "max_complete_div_mmHg") mmHg versus the zero-base Holden-Mertz model) and severe closed-eye interior corneal hypoxia (#R(data, "monod_closed_300_min_mmHg") mmHg minimum, fine-to-medium change #R(data, "monod_closed_min_rel21_pct")%).
  ],
  epistemic_note: [
    Lean 4 proves exact ODE uniqueness, all-time coordinate conjugacy, `[0, T]` trajectory inclusion in FormalGen's verified dynamical domain, endpoint equivalence of the continuous-time safe-vault window, and window-collapse conditions under the declared Stefan + Kelvin-Voigt + lumped series-resistance equations. Sandboxed JAX, SciPy, finite-volume Monod, and CalculiX simulations verify numerical convergence and map where lumped linear uptake and in-air tear-slab formulas diverge from distributed corneal metabolism and index-matched on-eye optics. Neither establishes human corneal edema thresholds or individual patient settling curves: clinical deployment requires serial OCT settling and pachymetry validation. Overnight orthokeratology epithelial remodeling is strictly outside scope.
  ],
)

= Introduction

Scleral contact lenses vault the entire cornea and rest on the bulbar conjunctiva overlying the anterior sclera, creating a sealed post-lens tear reservoir that rehabilitates irregular corneas and severe ocular surface disease (Barnett et al., 2021). Clinicians routinely evaluate two phenomena across a wear day: progressive vault reduction ("settling") documented by serial anterior-segment OCT (Kauffman et al., 2014), and anterior corneal oxygenation limited by BOTH the rigid lens and the stagnant post-lens tear layer (Michaud et al., 2012; Compañ et al., 2014). Importantly, oxygen transmissibility $"Dk"/t$ is not oxygen flux: actual corneal surface oxygen partial pressure $p_s$ depends on the total external diffusion resistance $R_e = t_L/"Dk"_L + v(t)/"Dk"_T$ coupled to corneal oxygen consumption (Holden & Mertz, 1984; Harvitt & Bonanno, 1999; Chhabra et al., 2009).

This work is strictly *scleral-only*: overnight orthokeratology (Ortho-K) alters post-removal refraction via regional corneal epithelial remodeling and is intentionally excluded as a distinct biological mechanism. Using unmodified FormalGen (Marom & Buehler, 2026) and Lean 4.12.0, we derive machine-checked continuous-time settling and safe-vault window laws, verify them against four independent sandboxed solvers (JAX RK4 / SciPy `DOP853`, 1D conservative finite-volume Monod PDE, CalculiX `CAX8` layered conjunctiva-sclera indentation, and JAX ABCD ray tracing), and delineate exactly where lumped linear uptake and in-air tear-slab approximations break down.

= Formal Verification: Continuous-Chain Conjugacy & Safe-Vault Laws

== Unmodified FormalGen Compositions (`continuous_chain` + `static_maps`)

We formally verify two complementary mechanisms with unmodified upstream FormalGen (`84c9d2a5`, Apache-2.0, zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

1. *Dynamical Conjugacy Composition (`continuous_chain` / `Dyn.lean`):* Models physical settling state $(h, s)$ governed by Stefan squeeze-film drainage $dot(h) = -kappa h^3$ and Kelvin-Voigt conjunctival creep $dot(s) = (s_infinity - s)/tau$ on the verified domain $h in (10^(-5), 2 times 10^(-3))$ m, $s in (-10^(-5), 5 times 10^(-4))$ m (strictly containing insertion $s(0) = 0$ in its interior), $kappa in [1, 10^5] "m"^(-2)"s"^(-1)$, $s_infinity in [10^(-5), 5 times 10^(-4)]$ m, $tau in [60, 86400]$ s, together with the nonlinear state morphism $alpha(h, s) = (d, w) = (s_infinity - s, 1/h^2)$ into integrable coordinates $(dot(d) = -d/tau, dot(w) = 2 kappa)$. FormalGen verifies #R(data, "fg_dyn_theorems") theorems and #R(data, "fg_dyn_axioms_audited") declarations (`accepted = True`), including finite ODE derivatives, pointwise vector-field commutation (`DynMorC.ofDerivOn`), and trajectory preservation.
2. *Oxygen Resistance & Gullstrand Optical Power Composition (`static_maps` / `Static.lean`):* Models the 3-stage static composition mapping $(t_L, v, p_e, p_b, F_1, F_2)$ through $R_e = t_L/"Dk"_L + v/"Dk"_T$, steady flux $J = (p_e - p_b)/(R_e + R_c)$, corneal surface tension $p_s = p_b + J R_c$, and thick tear-slab equivalent power $F_"tear" = F_1 + F_2 - (v/n_T) F_1 F_2$ in exact SI units (`m`, `Pa`, `m^2/(s*Pa)`, `m/s`, `1/m`; `1 Barrer = 7.500615758456563e-18 m^2/(s*Pa)`). FormalGen verifies #R(data, "fg_o2_theorems") theorems and #R(data, "fg_o2_axioms_audited") declarations (`accepted = True`).

== Direct Lean Bridges & Safe-Vault Window Theorems

Companion Lean bridge modules (#R(data, "bridge_p03_theorems") audited theorems) import both deterministic, SHA-256-verified proof wrappers (audited in `evidence/lean_audit.json`), distinguish the all-time coordinate identity from the domain-restricted dynamical morphism by proving `[0, T]` trajectory inclusion inside FormalGen's verified dynamical domain, and connect directly to #R(data, "core_p03_theorems") transport theorems and #R(data, "core_tear_theorems") tear-lens optics theorems:

#figure(
  table(
    columns: (auto, 1fr),
    inset: 6pt,
    stroke: 0.4pt + luma(170),
    fill: (x, y) => if y == 0 { rgb("#e9eff5") } else { none },
    [*Theorem Group*], [*Exact Machine-Checked Statement (Zero `sorry`; Standard Axioms Only)*],
    [Settling IVP Uniqueness], [Uniqueness of $h(t) = h_0 / sqrt(1 + 2 kappa h_0^2 t)$ and $s(t) = s_infinity (1 - e^(-t/tau))$ for the coupled Stefan and Kelvin-Voigt settling IVP via Mean Value Theorem invariance.],
    [Dynamical Conjugacy & Domain Inclusion], [(1) All-time coordinate identity: FormalGen's composed map along $(h(t), s(t))$ equals $(s_infinity e^(-t/tau), 1/h_0^2 + 2 kappa t)$ for all $t >= 0$. (2) Domain inclusion: for in-box parameters ($s_infinity < 500 space mu"m"$, $h_0 < 2000 space mu"m"$, $h(T) > 10 space mu"m"$), the entire trajectory stays strictly inside FormalGen's dynamical domain across all $t in [0, T]$, including insertion $s(0) = 0$.],
    [Series Oxygen Ceiling Equivalence], [Directly on FormalGen's 3-map static composition: $p_s = "cornealPo2"(R_e)$ and $F_"tear" = "gullstrandPower"$, with $p_s >= p^*$ iff $R_e <= R_c (p_e - p^*) / (p^* - p_b)$.],
    [Continuous-Time Safe-Vault Window (`safe_vault_window_iff`)], [For any wear horizon $T >= 0$: maintaining BOTH apical clearance $v(t) >= v_"min"$ AND oxygenation $p_s(t) >= p^*$ across every instant $t in [0, T]$ holds *if and only if* $v(T) >= v_"min"$ (end-of-day clearance) AND $v(0) <= "Dk"_T (R_c (p_e - p^*)/(p^* - p_b) - t_L/"Dk"_L)$ (insertion-time oxygen ceiling).],
    [Safe-Vault Window Collapse (`corollary_safe_vault_window_collapse`)], [Whenever total settling drop $h_0 - v(T)$ exceeds the oxygen-to-clearance margin $v_"max" - v_"min"$, *no* trajectory with initial vault $h_0$ can satisfy both safety bounds across $[0, T]$.],
    [In-Air Tear-Slab Settling Power Sign], [Directly on FormalGen's static composition: reducing vault from $v_1$ to $v_2 < v_1$ on an in-air tear slab with $F_1 F_2 < 0$ strictly reduces thick tear-slab equivalent optical power ($Delta F_"tear" < 0$).],
  ),
  caption: [Non-trivial Lean 4.12.0 dynamical, oxygen-transport, and optical theorems bridged directly to FormalGen.],
)

= Sandboxed Multi-Physics Verification & Model Breakdown Analysis

All numerical computations executed inside an isolated, network-free `bwrap` sandbox (`bin/sandbox-sim.sh`, float64 JAX, SciPy, and CalculiX `ccx 2.21`; Dhondt, 2004). All tolerances were frozen in `expected.json` (including separate $10^(-9)$ linear-FV and $10^(-8)$ Monod-FV flux-conservation gates) prior to solver execution:

#figure(
  table(
    columns: (1fr, auto, auto, auto),
    inset: 6pt,
    stroke: 0.4pt + luma(170),
    fill: (x, y) => if y == 0 { rgb("#e9eff5") } else { none },
    [*Independent Falsifier / Convergence Check*], [*Numerical Result*], [*Reference / Extrapolated*], [*Error / GCI*],
    [JAX float64 RK4 settling ($N = 200, 400, 800$, $T = 8$ h)], [Ratio $e_(400)/e_(800) =$ #R(data, "rk4_ratio_400_800")], [Exact Lean closed form (4th-order = 16)], [Direct vault err: #R(data, "rk4_800_max_err_um") µm],
    [SciPy `DOP853` cross-solver ($T = 8$ h)], [$v(8"h") =$ #R(data, "baseline_final_v_um") µm], [Exact Lean closed form], [Direct vault err: #R(data, "scipy_max_err_um") µm],
    [1D FV linear-uptake boundary ($N = 80$ cells/layer)], [$p_s =$ #R(data, "fv_linear_p_surf_mmHg") mmHg], [Exact Lean `cornealPo2`], [Rel err: #R(data, "fv_linear_rel_err_pct")%; flux imb: #R(data, "fv_linear_flux_imbalance") (gate $<= 10^(-9)$)],
    [1D FV Monod open-eye surface $p_s$ (`40 / 80 / 160`, $r = 2.0$)], [#R(data, "monod_coarse_mmHg") / #R(data, "monod_med_mmHg") / #R(data, "monod_fine_mmHg") mmHg], [$f_"extrap" =$ #R(data, "monod_extrap_mmHg") mmHg ($p =$ #R(data, "monod_obs_order"), AR #R(data, "monod_asym_ratio"))], [Fine GCI: #R(data, "monod_gci_fine_pct")%; flux imb: #R(data, "fv_monod_flux_imbalance")],
    [1D FV Monod closed-eye interior min (`40 / 80 / 160`, $r = 2.0$)], [#R(data, "monod_closed_min_coarse_mmHg") / #R(data, "monod_closed_min_med_mmHg") / #R(data, "monod_closed_min_fine_mmHg") mmHg], [Cell-center minimum (non-monotone 4th digit)], [Fine-med change: #R(data, "monod_closed_min_rel21_pct")% (gate $<= 0.5$%)],
    [CalculiX `CAX8` haptic $s_infinity = u_"relax" - u_"inst"$ (`24 / 96 / 384`, $r = 2.0$)], [#R(data, "haptic_coarse_um") / #R(data, "haptic_med_um") / #R(data, "haptic_fine_um") µm], [$f_"extrap" =$ #R(data, "haptic_extrap_um") µm ($p =$ #R(data, "haptic_obs_order"), AR #R(data, "haptic_asym_ratio"))], [Fine GCI: #R(data, "haptic_gci_fine_pct")%; RF err: #R(data, "haptic_rf_err_pct")%],
    [Independent JAX 2×2 ABCD tear-slab verification], [In-air: #R(data, "gullstrand_norm_300_D") / #R(data, "gullstrand_steep_300_D") D; On-eye 2-int.: #R(data, "gullstrand_on_eye_norm_300_D") / #R(data, "gullstrand_on_eye_steep_300_D") D], [In-air Lean `gullstrand_vault_shift`], [In-air err: #R(data, "gullstrand_max_err_D") D],
  ),
  caption: [Independent multi-physics verification and uniform $r = 2.0$ convergence receipts.],
)

== Safe Initial-Vault Window vs. Collapse Across Lens Designs

For our baseline 8-hour settling dynamics ($kappa = 250 "m"^(-2)"s"^(-1)$, $s_infinity = 100 space mu"m"$, $tau = 1.5$ h, $v_"min" = 100 space mu"m"$), exact inversion of `vault_horizon_iff` sets the minimum safe initial vault at *$h_(0,"min") =$ #R(data, "h0_min_um") µm* (at $h_0 = 350 space mu"m"$, 8-hour squeeze-film gap drops to #R(data, "baseline_final_h_um") µm and conjunctival creep reaches #R(data, "baseline_final_s_um") µm, leaving $v(8"h") =$ #R(data, "baseline_final_v_um") µm). Calibrating lumped zero-base corneal resistance $R_c$ to Holden & Mertz's (1984) daily-wear threshold ($"Dk"/t = 24.1 times 10^(-9) ("cm/s")("mL O"_2/("mL" dot "mmHg"))$, $p^* = 76$ mmHg open-eye) gives exact unrounded $R_c = 3.992 times 10^(-4)$ cm/Barrer (rounded to $4.0 times 10^(-4)$ cm/Barrer in our comparator) and reveals a sharp design boundary:

- *Thin high-Dk design ($t_L = 250 space mu"m"$, $"Dk"_L = 160$ Barrer):* Open-eye Holden-Mertz oxygen ceiling reaches $h_(0,"max") =$ #R(data, "win_250_160_max_um") µm. Under moderate settling combining our CalculiX haptic creep ($s_infinity =$ #R(data, "haptic_fine_um") µm) with the lower verified squeeze-film edge ($kappa = 1.0 "m"^(-2)"s"^(-1)$, giving $h_(0,"min") =$ #R(data, "h0_min_ccx_um") µm for $v_"min" = 100 space mu"m"$), a positive feasible window of *+#R(data, "win_250_160_ccx_width_um") µm* opens (shaded green in Figure 1B). Under heavy combined squeeze-film + creep settling ($h_(0,"min") =$ #R(data, "h0_min_um") µm), however, even this thin high-Dk lens collapses by #R(data, "win_250_160_width_um") µm—quantitatively explaining why modern fitting protocols minimize initial vault and rely on high-Dk thin optics (Michaud et al., 2012; Compañ et al., 2014).
- *Thick low-Dk collapse ($t_L = 450 space mu"m"$, $"Dk"_L = 100$ Barrer):* Even before accounting for settling, the lens consumes more than the entire external resistance budget, collapsing $h_(0,"max")$ to *#R(data, "win_450_100_max_um") µm* (window width *#R(data, "win_450_100_width_um") µm* $< 0$): by `corollary_safe_vault_window_collapse`, no initial vault satisfies both 8-hour clearance and insertion-time Holden-Mertz oxygenation.
- *Continuum FEA origin of $s_infinity$ (difference of two static elastic endpoints):* Modeling a 300 µm bulbar conjunctiva/Tenon's layer over a 650 µm scleral substrate ($E = 2.5$ MPa) under 5.5 kPa annular haptic seating pressure ($r in [6.8, 8.3]$ mm) in CalculiX `CAX8` as two static linear-elastic endpoints—instantaneous $E_0 = 0.08$ MPa (area-averaged indentation #R(data, "haptic_u_inst_fine_um") µm) and drained/relaxed $E_infinity = 0.010$ MPa (#R(data, "haptic_u_relax_fine_um") µm)—gives viscoelastic settling difference *$s_infinity = u_"relax" - u_"inst" =$ #R(data, "haptic_fine_um") µm*. Although Rayleigh-Ritz monotonicity holds for each elastic endpoint individually rather than automatically for their difference, the difference converges empirically monotonically across `24 → 96 → 384` elements (GCI #R(data, "haptic_gci_fine_pct")%, asymptotic ratio #R(data, "haptic_asym_ratio")), matching serial OCT settling ranges (Kauffman et al., 2014; Barnett et al., 2021).
- *In-air tear-slab Gullstrand formula vs. on-eye index-matched optics:* Independent JAX 2×2 ABCD confirms Lean's in-air Gullstrand formula (`n = 1.0 → 1.336 → 1.0`) to #R(data, "gullstrand_max_err_D") D, giving in-air equivalent-power shifts of *#R(data, "gullstrand_norm_300_D") D* (normal 7.80 mm) and *#R(data, "gullstrand_steep_300_D") D* (steep 6.20 mm) for 300 µm settling. Crucially, however, replacing external air with realistic scleral-GP ($n_L = 1.43$) and corneal ($n_c = 1.376$) bounding media collapses the two-interface tear-reservoir power shift to just *#R(data, "gullstrand_on_eye_norm_300_D") D* (normal) and *#R(data, "gullstrand_on_eye_steep_300_D") D* (steep)—demonstrating why naive in-air tear-slab equations must *not* be used as clinical settling over-refraction magnitudes without a full multi-surface on-eye vertex optical model.

== Where Lumped Linear Oxygen Uptake Diverges from Nonlinear Monod Metabolism

Comparing lumped linear resistance models against our independent 1D conservative finite-volume solver with saturating Michaelis-Menten/Monod corneal consumption ($Q_"max" = 3.0 times 10^(-5) "mL O"_2/("cm"^3 dot "s")$, $K_m = 2.2$ mmHg, $p_"aq" = 24.1$ mmHg, $"Dk"_"cornea" = 29.5$ Barrer; Chhabra et al., 2009) on the verified `80`-cell/layer grid (open-eye anterior surface Celik GCI #R(data, "monod_gci_med_pct")%; Celik et al., 2008) separates posterior-boundary differences from pure nonlinear uptake kinetics (Figure 2A):

- *Matched-posterior uptake-law divergence ($p_b = p_"aq" = 24.1$ mmHg, $R_c = 4.0 times 10^(-4)$ cm/Barrer):* Holding the posterior aqueous boundary fixed at $24.1$ mmHg in both models isolates the difference between distributed saturating Monod kinetics and lumped linear uptake, reaching *#R(data, "max_matched_div_mmHg") mmHg* (peak at #R(data, "max_matched_div_vault_um") µm in #raw(R(data, "max_matched_div_regime"))). Under open-eye wear (`350 µm, Dk 120, v = 300 µm`), Monod predicts anterior $p_s =$ #R(data, "monod_open_std_300_mmHg") mmHg versus matched-posterior linear #R(data, "linear_matched_open_std_300_mmHg") mmHg (and zero-base Holden-Mertz complete-model #R(data, "linear_open_std_300_mmHg") mmHg; complete-model difference up to #R(data, "max_complete_div_mmHg") mmHg at #R(data, "max_complete_div_vault_um") µm in #raw(R(data, "max_complete_div_regime"))), because physiological Michaelis-Menten consumption saturates near $Q_"max"$ once $p >> K_m = 2.2$ mmHg whereas linear uptake pulls excess flux proportionally to $p_s$.
- *Closed-eye severe interior hypoxia (`55 mmHg`, `350 µm, Dk 150, v = 300 µm`):* While matched-posterior linear uptake predicts anterior $p_s =$ #R(data, "linear_matched_closed_300_surf_mmHg") mmHg (zero-base linear #R(data, "linear_closed_300_surf_mmHg") mmHg) and Monod predicts anterior $p_s =$ #R(data, "monod_closed_300_surf_mmHg") mmHg, *modeled interior corneal oxygen falls to #R(data, "monod_closed_300_min_mmHg") mmHg* (below $K_m = 2.2$ mmHg; verified separately across `40 / 80 / 160` cells/layer at #R(data, "monod_closed_min_coarse_mmHg") / #R(data, "monod_closed_min_med_mmHg") / #R(data, "monod_closed_min_fine_mmHg") mmHg, fine-to-medium change #R(data, "monod_closed_min_rel21_pct")%)—demonstrating severe interior corneal hypoxia invisible to any surface-only lumped boundary model (Harvitt & Bonanno, 1999; Chhabra et al., 2009).

#figure(
  image("../evidence/fig1_p03_settling_window.png", width: 96%),
  caption: [(A) Eight-hour coupled scleral settling trajectory $v(t) = h(t) - s(t)$ decomposed into Stefan squeeze-film gap $h(t)$ and Kelvin-Voigt conjunctival creep $s(t)$ relative to apical clearance floor $v_"min" = 100 space mu"m"$. (B) Safe initial-vault feasibility map across lens $"Dk"_L$ and thickness $t_L$ comparing the CalculiX-coupled creep floor ($kappa = 1.0 "m"^(-2)"s"^(-1)$, #R(data, "h0_min_ccx_um") µm, green feasible region) and heavy combined settling floor (#R(data, "h0_min_um") µm, full window collapse).],
)

#figure(
  image("../evidence/fig2_p03_monod_vs_lumped.png", width: 96%),
  caption: [(A) Anterior corneal surface $p"O"_2$ vs. tear vault for independent 1D conservative FV nonlinear Monod corneal metabolism (solid) compared with matched-posterior ($p_b = 24.1$ mmHg) lumped linear uptake (dashed) across three open-eye scleral designs and closed-eye wear (55 mmHg). (B) Uniform $r = 2.0$ 3-mesh convergence toward Richardson $f_"extrap"$ for both CalculiX `CAX8` layered haptic settling and 1D FV open-eye Monod surface $p_s$.],
)

= Verification Scope, Limitations, and Proposed Serial OCT Validation

#figure(
  table(
    columns: (auto, 1fr),
    inset: 6pt,
    stroke: 0.4pt + luma(170),
    fill: (x, y) => if y == 0 { rgb("#e9eff5") } else { none },
    [*Epistemic Layer*], [*Scope & Verification Status in This Study*],
    [Mathematically Proved (Lean 4.12.0)], [Unmodified FormalGen `continuous_chain` nonlinear ODE conjugacy (`Dyn.lean`) and `static_maps` series oxygen + in-air Gullstrand proof artifacts; exact IVP uniqueness, `[0, T]` trajectory inclusion inside FormalGen's verified dynamical domain (including $s(0) = 0$), endpoint-only equivalence of the continuous-time safe-vault window (`safe_vault_window_iff`), window-collapse impossibility, and in-air tear-slab settling sign theorem (zero `sorry`; standard Lean axioms only).],
    [Numerically Verified (JAX, SciPy, FV, CalculiX)], [Direct-vault 4th-order JAX RK4 and SciPy `DOP853` ODE checks; linear-uptake FV match and separate flux conservation ($10^(-9)$ linear, $10^(-8)$ Monod); uniform $r = 2.0$ 3-mesh GCI for open-eye 1D FV Monod surface $p_s$ (#R(data, "monod_gci_fine_pct")%) and CalculiX `CAX8` elastic-endpoint haptic creep difference (#R(data, "haptic_fine_um") µm, GCI #R(data, "haptic_gci_fine_pct")%); separate closed-eye interior minimum refinement (#R(data, "monod_closed_min_rel21_pct")%); matched-posterior Monod vs. linear divergence (#R(data, "max_matched_div_mmHg") mmHg); independent JAX ABCD verification of in-air tear-slab vs. on-eye index-matched settling shifts.],
    [Requires Bench / Clinical Validation], [Real scleral tear reservoirs experience blink-driven tear exchange, non-uniform toric landing zones, layered epithelial/stromal/endothelial Monod kinetics, and hyperelastic/poroelastic conjunctival deformation (note relaxed endpoint strain reaches ~27% in the linear-elastic haptic approximation, motivating future nonlinear poroelastic FEA). Overnight Ortho-K epithelial remodeling is explicitly excluded. Next step: prospective serial anterior-segment OCT vault-settling + corneal pachymetry validation across standardized scleral lens thicknesses and Dk values.],
  ),
  caption: [Explicit separation of formally proved mathematics, multi-physics numerical verification, and required clinical validation.],
)

= References

1. Marom, L., & Buehler, M. J. (2026). FormalGen: Agentic formalization and verification of physical mechanisms for compositional design. _arXiv:2611.41809_, `https://github.com/lamm-mit/FormalGen` (Apache-2.0).
2. Holden, B. A., & Mertz, G. W. (1984). Critical oxygen levels to avoid corneal edema for daily and extended wear contact lenses. _Investigative Ophthalmology & Visual Science_, 25(10), 1161–1167. PMID: `6592160`.
3. Harvitt, D. M., & Bonanno, J. A. (1999). Re-evaluation of the oxygen diffusion model for predicting minimum contact lens Dk/t values needed to avoid corneal anoxia. _Optometry and Vision Science_, 76(10), 712–719. DOI: `10.1097/00006324-199910000-00023`, PMID: `10524787`.
4. Chhabra, M., Prausnitz, J. M., & Radke, C. J. (2009). Modeling corneal metabolism and oxygen transport during contact lens wear. _Optometry and Vision Science_, 86(5), 454–466. DOI: `10.1097/OPX.0b013e31819f9e70`, PMID: `19357555`.
5. Michaud, L., van der Worp, E., Brazeau, D., Warde, R., & Giasson, C. J. (2012). Predicting estimates of oxygen transmissibility for scleral lenses. _Contact Lens and Anterior Eye_, 35(6), 266–271. DOI: `10.1016/j.clae.2012.07.004`, PMID: `22878418`.
6. Compañ, V., Oliveira, C., Aguilella-Arzo, M., Mollá, S., Peixoto-de-Matos, S. C., & González-Méijome, J. M. (2014). Oxygen diffusion and edema with modern scleral rigid gas permeable contact lenses. _Investigative Ophthalmology & Visual Science_, 55(10), 6421–6429. DOI: `10.1167/iovs.14-14038`, PMID: `25190661`.
7. Kauffman, M. J., Gilmartin, C. A., Bennett, E. S., & Bassi, C. J. (2014). A comparison of the short-term settling of three scleral lens designs. _Optometry and Vision Science_, 91(12), 1462–1466. DOI: `10.1097/OPX.0000000000000409`, PMID: `25279781`.
8. Barnett, M., Courey, C., Fadel, D., Lee, K., Michaud, L., Montani, G., van der Worp, E., Vincent, S. J., Walker, M., Bilkhu, P., & Morgan, P. B. (2021). CLEAR – Scleral lenses. _Contact Lens and Anterior Eye_, 44(2), 270–288. DOI: `10.1016/j.clae.2021.02.001`, PMID: `33775380`.
9. Celik, I. B., Ghia, U., Roache, P. J., & Freitas, C. J. (2008). Procedure for estimation and reporting of uncertainty due to discretization in CFD applications. _Journal of Fluids Engineering_, 130(7), 078001. DOI: `10.1115/1.2960953`.
10. Dhondt, G. (2004). _The Finite Element Method for Three-Dimensional Thermomechanical Applications_. John Wiley & Sons, ISBN `978-0-470-85752-6`.
