// Compile from the repository root: typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
#import "opto_paper.typ": opto_paper, R, doi_link, toprule, midrule, bottomrule

#let data = json("../evidence/results.json")
#let expected = json("../evidence/expected.json")
#let fp = expected.frozen_parameters

// Gate limits come from the receipts. A missing or repeated gate aborts compilation.
#let gate(check_id) = {
  let hits = data.checks.filter(c => c.check_id == check_id)
  assert.eq(hits.len(), 1, message: "Gate not found exactly once in receipts: " + check_id)
  hits.first()
}
#let pct(x) = calc.round(100 * x, digits: 4)
#let pow10(x) = $10^(#int(calc.round(calc.log(x))))$
#let sci(value) = {
  let (mantissa, exponent) = value.split("e")
  $#mantissa times 10^(#int(exponent))$
}
#let signed(value) = value.replace("-", "−")

// Print the magnitude of a stored float with a fixed number of decimals.
#let fixed(x, digits) = {
  let unit = calc.pow(10, digits)
  let scaled = int(calc.round(calc.abs(x) * unit))
  let fraction = str(calc.rem(scaled, unit))
  str(calc.quo(scaled, unit)) + "." + "0" * (digits - fraction.len()) + fraction
}
#let signed_fixed(x, digits) = {
  let sign = if x < 0 { "−" } else { "" }
  sign + fixed(x, digits)
}
#let sci_float(x) = {
  let exponent = int(calc.floor(calc.log(x)))
  $#fixed(x / calc.pow(10.0, exponent), 1) times 10^(#exponent)$
}
#let um(metres) = str(int(calc.round(1e6 * metres)))

// The closed forms and the frozen parameters must reproduce the headline settling and window values.
#let horizon = fp.wear_horizon_s
#let gap_end(h0, kappa) = h0 / calc.sqrt(1 + 2 * kappa * h0 * h0 * horizon)
#let creep_end(s_inf) = s_inf * (1 - calc.exp(-horizon / fp.tau_baseline_s))
#let vault_floor_um(kappa, s_inf) = {
  let target = fp.v_min_clearance_m + creep_end(s_inf)
  1e6 * target / calc.sqrt(1 - 2 * kappa * horizon * target * target)
}
#let finest = data.haptic_rows.last()
#let heavy_floor = vault_floor_um(fp.kappa_baseline_inv_m2_s, fp.s_inf_baseline_m)
#let creep_floor = vault_floor_um(1.0, 1e-6 * finest.s_inf_um)
#assert.eq(fixed(1e6 * gap_end(fp.h0_baseline_m, fp.kappa_baseline_inv_m2_s), 1), R(data, "baseline_final_h_um"))
#assert.eq(fixed(1e6 * creep_end(fp.s_inf_baseline_m), 1), R(data, "baseline_final_s_um"))
#assert.eq(fixed(heavy_floor, 1), R(data, "h0_min_um"))
#assert.eq(fixed(creep_floor, 1), R(data, "h0_min_ccx_um"))

// Oxygen ceilings of the simulated designs.
#let designs = data.window_curves.values().flatten()
#let design(thickness, dk) = data.window_curves.at(str(thickness)).find(d => d.dk_L == dk)
#let feasible = designs.filter(d => d.h0_max_um >= creep_floor)
#assert.eq(feasible.len(), 4)
#assert(designs.all(d => d.h0_max_um < heavy_floor))
#assert.eq(signed_fixed(design(250, 160).h0_max_um, 1), signed(R(data, "win_250_160_max_um")))
#assert.eq(signed_fixed(design(450, 100).h0_max_um, 1), signed(R(data, "win_450_100_max_um")))
#assert.eq(signed_fixed(design(250, 160).window_width_um, 1), signed(R(data, "win_250_160_width_um")))
#assert.eq(signed_fixed(design(450, 100).window_width_um, 1), signed(R(data, "win_450_100_width_um")))
#assert.eq(fixed(design(250, 160).h0_max_um - creep_floor, 1), R(data, "win_250_160_ccx_width_um"))

// The linear ceiling as a transmissibility, and the effect of rounding the corneal resistance.
#let floor_ratio = (fp.p_ext_open_mmHg - fp.p_star_holden_mertz_mmHg) / fp.p_star_holden_mertz_mmHg
#let ceiling_dkt = 0.01 / (fp.R_cornea_cm_per_barrer * floor_ratio)
#let exact_rc = 1 / (2410 * floor_ratio)
#let rounding_um = 1e4 * fp.dk_tear_barrer * (fp.R_cornea_cm_per_barrer - exact_rc) * floor_ratio
#assert.eq(fixed(1e4 * exact_rc, 3), "3.992")

// Swept vaults between which the Monod surface tension falls below the oxygen floor.
#let monod_bracket(regime) = {
  let met = data.o2_sweep.at(regime).filter(r => r.monod_p_surf_mmHg >= fp.p_star_holden_mertz_mmHg)
  let last = met.last().vault_um
  assert.eq(met.len() * 50, int(last), message: "Monod tension is not monotone across the floor: " + regime)
  (last, last + 50)
}
#let thin_monod = monod_bracket("thin_highdk_open")
#let std_monod = monod_bracket("std_open")
#let thick_monod = monod_bracket("thick_lowdk_open")
#assert(thin_monod.first() > heavy_floor and std_monod.first() > heavy_floor)
#assert(thick_monod.first() > creep_floor and thick_monod.last() < heavy_floor)

// Uptake-law differences.
#let sweep_row(regime, vault) = data.o2_sweep.at(regime).find(r => r.vault_um == vault)
#let law_gap(r) = r.monod_p_surf_mmHg - r.linear_matched_p_surf_mmHg
#let open_gap = calc.max(..("thin_highdk_open", "std_open", "thick_lowdk_open").map(k => data.o2_sweep.at(k).map(law_gap)).flatten())
#let closed_gap = calc.abs(law_gap(sweep_row("std_closed", 500)))
#assert.eq(open_gap, law_gap(sweep_row("thin_highdk_open", 100)))
#assert(closed_gap > open_gap)
#assert.eq(fixed(law_gap(sweep_row("std_closed", 500)), 1), R(data, "max_matched_div_mmHg"))
#assert(data.o2_sweep.std_closed.all(r => law_gap(r) < 0))
#assert(law_gap(sweep_row("thick_lowdk_open", 400)) > 0 and law_gap(sweep_row("thick_lowdk_open", 450)) < 0)
#assert.eq((data.max_matched_div_regime, data.max_matched_div_vault_um), ("std_closed", "500"))
#assert.eq((data.max_complete_div_regime, data.max_complete_div_vault_um), ("thin_highdk_open", "200"))
#let reference_row = sweep_row("std_open", 100)
#assert.eq(fixed(reference_row.dk_t_eff_units, 1), "24.0")

// Optics rows at 300 µm of settling.
#let optics(case) = data.gullstrand_cases.find(r => r.case == case and r.dv_um == 300)
#assert.eq(signed_fixed(optics("normal_cornea").df_in_air_lean_D, 3), signed(R(data, "gullstrand_norm_300_D")))
#assert.eq(signed_fixed(optics("steep_keratoconus").df_on_eye_interface_jax_D, 3), signed(R(data, "gullstrand_on_eye_steep_300_D")))

// Theorem counts come from the Lean sources and must match the receipts. All numerical gates must pass.
#let count_matches(path, pattern) = read(path).matches(regex("(?m)^" + pattern)).len()
#let dyn_path = "../lean/FormalGenP03DynCertificate.lean"
#let o2_path = "../lean/FormalGenP03O2Certificate.lean"
#let transport_path = "../lean/OptoFormalCore/ScleralTransport.lean"
#let bridge_path = "../lean/Projects/P03.lean"
#assert.eq(count_matches(dyn_path, "theorem "), data.fg_dyn_theorems)
#assert.eq(count_matches(dyn_path, "#print axioms "), data.fg_dyn_axioms_audited)
#assert.eq(count_matches(o2_path, "theorem "), data.fg_o2_theorems)
#assert.eq(count_matches(o2_path, "#print axioms "), data.fg_o2_axioms_audited)
#assert.eq(count_matches("../lean/Projects/P03DynCert.lean", "theorem "), data.fg_dyn_theorems)
#assert.eq(count_matches("../lean/Projects/P03O2Cert.lean", "theorem "), data.fg_o2_theorems)
#assert.eq(count_matches(transport_path, "theorem "), data.core_p03_theorems)
#assert.eq(count_matches("../lean/OptoFormalCore/TearLens.lean", "theorem "), data.core_tear_theorems)
#assert.eq(count_matches(bridge_path, "theorem "), data.bridge_p03_theorems)
#assert.eq(count_matches("../lean/Projects/P03Audit.lean", "#print axioms "), data.bridge_p03_theorems)
#let bridges = count_matches(bridge_path, "theorem bridge_")
#let corollaries = count_matches(bridge_path, "theorem corollary_")
#assert.eq((bridges, corollaries), (5, 1))
#let private_lemmas = count_matches(transport_path, "private theorem ")
#assert.eq(private_lemmas, 2)
#let dyn_upstream = count_matches(dyn_path, "#print axioms FormalGen\\.")
#let o2_upstream = count_matches(o2_path, "#print axioms FormalGen\\.")
#assert.eq(data.checks.len(), 14)
#assert(data.checks.all(c => c.passed))
// Frozen inputs that the text also states as plain numbers.
#assert(calc.abs(fp.barrer_si - 7.500615758456563e-18) < 1e-31)
#assert.eq((fp.p_star_holden_mertz_mmHg, fp.p_ext_closed_mmHg), (76, 55))
#assert.eq((horizon, um(fp.v_min_clearance_m)), (8 * 3600, "100"))

#show: opto_paper.with(
  title: "Formal Safe-Vault Window Laws for Scleral Contact Lenses: Coupled Settling Dynamics, Multi-Layer Oxygen Transport, and Nonlinear Monod Breakdown",
  running_title: "Safe-Vault Window Laws for Scleral Contact Lenses",
  subtitle: [Machine-Checked Dynamical and Static Proofs with JAX, Finite-Volume, and CalculiX Simulations],
  authors: ("Christopher Hamilton, O.D.",),
  affiliations: ("Hamilton Eye, Brandon, Florida, USA",),
  orcid: "0009-0007-5367-8615",
  email: "christopherhamiltonresearch@gmail.com",
  date: "December 17, 2026 (v1.1.0; first released December 9, 2026)",
  doi: "10.5281/zenodo.25332124",
  concept_doi: "10.5281/zenodo.25052796",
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
    A scleral lens must vault the cornea all day, but a deep tear reservoir slows oxygen delivery. We ask when one initial vault can satisfy both a clearance floor and an oxygen floor. Lean 4 proofs linked to FormalGen show that, for monotone settling and linear oxygen uptake, both floors hold throughout wear exactly when the vault clears its floor at the end and does not exceed an oxygen ceiling at insertion. In a heavy 8-hour settling scenario, the initial vault must be at least about #R(data, "h0_min_um")~µm (#fixed(heavy_floor, 2)~µm). The linear ceiling of a thin, highly permeable lens (250 µm, Dk 160) is only #R(data, "win_250_160_max_um")~µm, so no vault works. If creep dominates, with an amplitude of #R(data, "haptic_fine_um")~µm from a finite-element haptic model, a window of #R(data, "win_250_160_ccx_width_um")~µm opens. Replacing the lumped corneal resistance with a spatially resolved finite-volume cornea using saturating Monod uptake at matched aqueous tension changes the predicted surface oxygen tension by up to #R(data, "max_matched_div_mmHg")~mmHg. With it, the same lens stays above the 76 mmHg floor at #thin_monod.first()~µm, so the collapse depends on the linear criterion. In closed-eye wear, modeled interior oxygen falls to #R(data, "monod_closed_300_min_mmHg")~mmHg. Settling by 300 µm on a steep cornea shifts tear-lens power by #signed(R(data, "gullstrand_steep_300_D"))~D in air but only #signed(R(data, "gullstrand_on_eye_steep_300_D"))~D between lens and cornea. The models establish neither human edema thresholds nor patient settling curves. Clinical use requires serial optical coherence tomography and pachymetry. Overnight orthokeratology is outside the scope.
  ],
)

= Introduction

Scleral contact lenses vault the entire cornea and rest on the conjunctiva over the anterior sclera. The tear reservoir beneath them rehabilitates irregular corneas and eyes with severe ocular surface disease @barnett2021. Two processes matter during a wear day. The vault shrinks as the lens settles, which serial anterior-segment optical coherence tomography (OCT) can measure @kauffman2014. The cornea also receives less oxygen, because both the rigid lens and the stagnant tear layer resist diffusion @michaud2012 @compan2014.

These processes pull the initial vault $h_0$ in opposite directions. It must be tall enough to prevent apical touch after hours of tear-film squeeze-out and conjunctival settling. It must also be shallow enough at insertion to limit the oxygen resistance of the reservoir.

Oxygen transmissibility ($"Dk"\/t$) is not oxygen flux. The oxygen tension at the corneal surface depends on the total external resistance and on how much oxygen the cornea consumes @holden1984 @harvitt1999 @chhabra2009. A limit on lens transmissibility alone therefore does not determine a safe vault.

We combine machine-checked proofs with numerical models. The proofs give the exact window of safe initial vaults for a simplified settling and oxygen model. Four numerical tools then check the formulas and test where the simplifications fail: ordinary differential equation (ODE) solvers, a finite-volume model of corneal oxygen uptake, a finite-element model of haptic seating, and paraxial ray matrices.

The study covers scleral lenses only. Overnight orthokeratology changes refraction after lens removal through regional remodeling of the corneal epithelium. That is a distinct biological mechanism, and we exclude it. @fig:window previews the main settling trajectory and linear oxygen-ceiling trade-off.

#figure(
  image("figures/fig1_settling_window.pdf", width: 100%),
  caption: [Settling and the linear oxygen ceiling. (a) Film gap, conjunctival creep, and apical vault over 8 hours for the baseline heavy case. The dotted line is the 100 µm clearance floor. (b) Largest initial vault that keeps the surface tension at or above 76 mmHg under the zero-base linear model, for three lens thicknesses. Horizontal lines mark the smallest initial vault for heavy (about #R(data, "h0_min_um")~µm) and creep-dominated (about #R(data, "h0_min_ccx_um")~µm) settling. The shaded region marks initial vaults where the 250 µm lens satisfies both floors when creep dominates; each thickness uses its own ceiling curve (for the 350 µm lens, the continuous ceiling crosses the creep floor near Dk 173.8, and Dk 180 is the only sampled feasible permeability). Every ceiling lies below the heavy-settling line.],
) <fig:window>

= Formal Models

== FormalGen Compositions

The settling model tracks the fluid-film gap $h$ and the conjunctival creep $s$. The gap drains by a Stefan squeeze-film law, and the tissue creeps as a Kelvin-Voigt solid:

$ dot(h) = -kappa h^3, quad dot(s) = (s_infinity - s) / tau, quad h(0) = h_0, quad s(0) = 0, quad v = h - s. $

Here $kappa$ is the drainage coefficient, $s_infinity$ the creep amplitude, $tau$ the creep time, and $v$ the apical vault. The two equations are independent of each other and couple only through $v$. Their solutions are

$ h(t) = h_0 / sqrt(1 + 2 kappa h_0^2 t), quad s(t) = s_infinity (1 - e^(-t\/tau)). $

The oxygen model places the lens (thickness $t_L$, permeability $"Dk"_L$) and the tear layer (permeability $"Dk"_T$) in series with a lumped corneal resistance $R_c$. With external tension $p_e$ and posterior tension $p_b$, the external resistance $R_e$, the flux $J$, and the surface tension $p_s$ are

$ R_e = t_L / "Dk"_L + v / "Dk"_T, quad J = (p_e - p_b) / (R_e + R_c), quad p_s = p_b + J R_c. $

The same composition carries the thick tear-lens power $F_"tear" = F_1 + F_2 - (v\/n_T) F_1 F_2$, where $F_1$ and $F_2$ are the surface powers and $n_T$ is the tear index.

FormalGen @marom2026 compiles such models into Lean 4 proofs and audits their axioms. Unmodified upstream FormalGen (commit `84c9d2a5`, Apache-2.0) accepts two compositions under Lean 4.12.0 (`accepted = True`):

+ *Settling* (`continuous_chain`). The map $(h, s) |-> (d, w) = (s_infinity - s, 1\/h^2)$ carries the nonlinear system to the linear system $dot(d) = -d\/tau$, $dot(w) = 2 kappa$. The artifact contains #R(data, "fg_dyn_theorems") theorems and audits the axioms of #R(data, "fg_dyn_axioms_audited") declarations. They cover finite derivatives, commutation of the two vector fields (`DynMorC.ofDerivOn`), and the mapping of trajectories.
+ *Oxygen and tear power* (`static_maps`). Three maps compute $R_e$ (`map_0`), flux $J$ together with tear power $F_"tear"$ (`map_1`), and surface tension $p_s$ while passing $F_"tear"$ through (`map_2`) in exact SI units, with 1 Barrer $= 7.500615758456563 times 10^(-18)$ m²/(s·Pa). The artifact contains #R(data, "fg_o2_theorems") theorems and audits #R(data, "fg_o2_axioms_audited") declarations.

The audited declarations include #dyn_upstream and #o2_upstream from FormalGen's own library. All proofs use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and none contains `sorry`. Both artifacts also check domains, units, and equality with a frozen reference formula. They do not bound any clinical error.

The settling domain is $10^(-5) < h < 2 times 10^(-3)$ m and $-10^(-5) < s < 5 times 10^(-4)$ m, so insertion at $s = 0$ lies in its interior. Its parameters satisfy $1 <= kappa <= 10^5$ m#super[−2]·s#super[−1], $10^(-5) <= s_infinity <= 5 times 10^(-4)$ m, and $60 <= tau <= 86400$ s. The map is a proved one-way change of variables. We do not formalize its inverse.

== Safe-Vault Theorems

The module `Projects.P03` imports both artifacts through namespace wrappers whose text is verified by SHA-256. It proves #R(data, "bridge_p03_theorems") theorems: #bridges bridges, which apply to FormalGen's emitted objects, and #corollaries corollary on real-valued inputs. The shared library `OptoFormalCore` supplies #R(data, "core_p03_theorems") public transport theorems, supported by #private_lemmas private lemmas, and #R(data, "core_tear_theorems") tear-lens theorems, of which two concern settling. @tbl:theorems states the main results.

#figure(
  table(
    columns: (2.55in, 1fr),
    inset: (x: 4pt, y: 2.8pt),
    align: left + top,
    toprule,
    table.header([*Lean theorem*], [*Proved statement*]),
    midrule,
    [`stefanGap_unique` \ `conjSettle_unique`],
    [For $h_0 > 0$ and $kappa >= 0$, every positive solution of the film equation on $[0, T]$ with $h(0) = h_0$ equals $h(t)$. For $tau > 0$, every solution of the creep equation on the whole real line with $s(0) = 0$ equals $s(t)$.],
    [`vault_horizon_iff`],
    [For $h_0 > 0$, $kappa >= 0$, $s_infinity >= 0$, $tau > 0$, and $T >= 0$, the vault satisfies $v(t) >= v_"min"$ on all of $[0, T]$ if and only if $v(T) >= v_"min"$.],
    [`oxygen_floor_iff` \ `bridge_p03_o2_floor_iff`],
    [If $p_b < p^* < p_e$ and $R_e, R_c > 0$, then $p_s >= p^*$ if and only if $R_e <= R_c (p_e - p^*)\/(p^* - p_b)$. The bridge states this on FormalGen's composition.],
    [`safe_vault_window_iff`],
    [Under the conditions above, with positive lens and tear parameters, $T >= 0$, and $v_"min" >= 0$, both $v(t) >= v_"min"$ and $p_s (t) >= p^*$ hold on all of $[0, T]$ if and only if $v(T) >= v_"min"$ and $v(0) <= "Dk"_T (R_c (p_e - p^*)\/(p^* - p_b) - t_L\/"Dk"_L)$.],
    [`corollary_safe_vault_window_collapse`],
    [Let $v_"max"$ be the right side of the last inequality. If $v_"max" - v_"min" < h_0 - v(T)$, the trajectory that starts at $h_0$ violates at least one floor on $[0, T]$.],
    [`bridge_p03_dyn_conjugacy_matches_core`],
    [FormalGen's settling map sends $(h(t), s(t))$ to $(s_infinity e^(-t\/tau), 1\/h_0^2 + 2 kappa t)$ for every $t >= 0$.],
    [`bridge_p03_trajectory_in_dyn_domain`],
    [For parameters in the settling domain with $s_infinity < 500$ µm, $h_0 < 2000$ µm, and $h(T) > 10$ µm, the trajectory stays inside that domain on all of $[0, T]$, including $s(0) = 0$.],
    [`bridge_p03_o2_candidate_matches_core`],
    [FormalGen's static composition equals the library functions for $p_s$ and $F_"tear"$.],
    [`gullstrand_vault_shift` \ `gullstrand_vault_shift_neg` \ `bridge_p03_settling_power_shift_neg`],
    [$Delta F_"tear" = -((v_2 - v_1)\/n_T) F_1 F_2$. If $n_T > 0$, $F_1 F_2 < 0$, and $v_2 < v_1$, then $Delta F_"tear" < 0$. The bridge states the sign result on FormalGen's composition.],
    bottomrule,
  ),
  caption: [Main machine-checked results (Lean 4.12.0). Names that begin with `bridge` or `corollary` belong to `Projects.P03`. All others belong to the shared library. Every proof uses standard axioms only and contains no `sorry`.],
) <tbl:theorems>

The window theorem reduces a condition over every instant of wear to two checks. The vault only falls, so clearance is hardest at the end of wear. Surface oxygen only rises as the vault falls, so oxygenation is hardest at insertion.

Clearance also sets the smallest safe initial vault. With $H = v_"min" + s(T)$, inverting $v(T) >= v_"min"$ gives

$ h_(0,"min") = H / sqrt(1 - 2 kappa T H^2) quad "when" quad 2 kappa T H^2 < 1. $

If the radicand is not positive, no initial vault meets the clearance floor. This inversion is elementary algebra in the study code and is not a Lean theorem. The collapse corollary covers one given $h_0$. The statement that no initial vault works uses the inversion as well, except where $v_"max" < v_"min"$. There it follows directly, because the vault never exceeds $h_0$.

= Numerical Methods

== Settling and Oxygen

@tbl:inputs lists the inputs. The heavy settling case combines film drainage with creep. The creep-dominated case uses the smallest drainage coefficient inside the FormalGen domain and takes $s_infinity$ from the haptic model. These are scenarios, not fits to patient data.

#figure(
  table(
    columns: (1.35in, 1fr),
    inset: (x: 4pt, y: 2.8pt),
    align: left + top,
    toprule,
    table.header([*Model part*], [*Inputs*]),
    midrule,
    [Settling],
    [$T =$ #(fp.wear_horizon_s / 3600)~h, baseline $h_0 =$ #um(fp.h0_baseline_m)~µm, $tau =$ #(fp.tau_baseline_s / 3600)~h, $v_"min" =$ #um(fp.v_min_clearance_m)~µm. Heavy case: $kappa =$ #fp.kappa_baseline_inv_m2_s~m#super[−2]·s#super[−1], $s_infinity =$ #um(fp.s_inf_baseline_m)~µm. Creep-dominated case: $kappa = 1.0$~m#super[−2]·s#super[−1], $s_infinity =$ #R(data, "haptic_fine_um")~µm.],
    [Lens and tears],
    [$"Dk"_T =$ #fp.dk_tear_barrer~Barrer, $n_T =$ #fp.n_tear. Open eye: $p_e =$ #fp.p_ext_open_mmHg~mmHg. Closed eye: $p_e =$ #fp.p_ext_closed_mmHg~mmHg.],
    [Linear uptake],
    [$R_c =$ #sci_float(fp.R_cornea_cm_per_barrer) cm/Barrer, $p^* =$ #fp.p_star_holden_mertz_mmHg~mmHg, and $p_b = 0$ (zero-base) or #fp.p_aq_mmHg~mmHg (matched).],
    [Monod uptake],
    [Cornea of #calc.round(1e4 * fp.t_cornea_cm)~µm with Dk #fp.dk_cornea_barrer~Barrer, $Q_"max" =$ #sci_float(1e-11 * fp.q_max_scaled) mL O#sub[2]/(cm³·s), $K_m =$ #fp.k_m_mmHg~mmHg, aqueous tension #fp.p_aq_mmHg~mmHg.],
    [Haptic seating],
    [Pressure 5.5 kPa on radii 6.8 to 8.3 mm of a flat annulus (5 to 10 mm). Conjunctiva and Tenon's layer: 300 µm, Poisson's ratio 0.40, modulus 0.08 MPa (instantaneous) or 0.010 MPa (relaxed). Sclera: 650 µm, 2.5 MPa, Poisson's ratio 0.45.],
    bottomrule,
  ),
  caption: [Model inputs. All are assumed or taken from the literature, and none is fitted to settling data.],
) <tbl:inputs>

The corneal resistance $R_c$ is calibrated to the daily-wear criterion of #cite(<holden1984>, form: "prose"), $"Dk"\/t = 24.1 times 10^(-9)$ (cm/s)(mL O#sub[2]/(mL·mmHg)), at a surface tension of 76 mmHg in the open eye with $p_b = 0$. This gives $R_c = #fixed(1e4 * exact_rc, 3) times 10^(-4)$ cm/Barrer, which the study rounds to $4.0 times 10^(-4)$. Rounding raises every ceiling below by about #fixed(rounding_um, 1)~µm.

The linear model terminates the tear layer at a lumped corneal resistance with flux $(p_s - p_b) \/ R_c$. Corneal metabolism instead saturates across a finite tissue thickness. We therefore solve steady one-dimensional diffusion through lens, tears, and a spatially resolved cornea with distributed Monod uptake $Q = Q_"max" p\/(K_m + p)$ @chhabra2009, using a conservative finite-volume scheme. Two linear comparators separate the posterior boundary from the corneal transport model. The matched comparator shares the aqueous tension $p_b = p_"aq"$ with the Monod solver, so it contrasts lumped linear corneal resistance against spatially resolved corneal diffusion with saturating Monod consumption. The zero-base comparator is the complete calibrated model.

== Haptic Indentation Model

Two linear static (`*STEP`, `*STATIC`) solutions in CalculiX 2.21 @dhondt2004 estimate the creep amplitude using 8-node serendipity quadratic axisymmetric solid elements (CAX8, with full-circle reaction forces scaled by 180 for the 2° wedge) for a conjunctival layer on sclera, with its base fixed. One solution uses the instantaneous conjunctival modulus and the other uses the relaxed modulus. Their difference in area-averaged indentation (integrated by composite Simpson quadrature over the loaded annulus) defines $s_infinity = u_"relax" - u_"inst"$.

On the finest mesh, the indentations are #R(data, "haptic_u_inst_fine_um") and #R(data, "haptic_u_relax_fine_um")~µm, so $s_infinity =$ #R(data, "haptic_fine_um")~µm. Serial OCT studies report settling on a similar scale @kauffman2014 @barnett2021. This is not a validation, because OCT measures the total loss of vault and not tissue creep alone. The relaxed indentation is about #fixed(finest.u_relax_um / 3, 1)% of the layer thickness, which strains the linear-elastic assumption.

== Convergence and Benchmarks

@tbl:benchmarks compares the solvers with closed forms and conservation laws. @tbl:mesh reports three uniformly refined grids, following #cite(<celik2008>, form: "prose").

#figure(
  table(
    columns: (1.55fr, 1.25fr, 1fr),
    align: left + top,
    toprule,
    table.header([*Check*], [*Result*], [*Limit*]),
    midrule,
    [Runge-Kutta vault error, 800 steps],
    [#sci(R(data, "rk4_800_max_err_um"))~µm],
    [#pow10(gate("jax_rk4_settling_accuracy").limit)~m],
    [Runge-Kutta error ratio, 400 to 800 steps (film gap only)],
    [#R(data, "rk4_ratio_400_800") (fourth order: 16)],
    [#gate("jax_rk4_4th_order_ratio").limit.first() to #gate("jax_rk4_4th_order_ratio").limit.last()],
    [SciPy `DOP853` vault error],
    [#sci(R(data, "scipy_max_err_um"))~µm],
    [#pow10(gate("scipy_dop853_cross_check").limit)~m],
    [Finite-volume solver with linear uptake (80 cells/layer), $p_s =$ #R(data, "fv_linear_p_surf_mmHg")~mmHg],
    [Relative error #sci_float(gate("fv_linear_vs_lean_exact").value)],
    [#pct(gate("fv_linear_vs_lean_exact").limit)%],
    [Flux imbalance, linear uptake],
    [#sci(R(data, "fv_linear_flux_imbalance"))],
    [#pow10(gate("fv_linear_flux_conservation").limit)],
    [Flux imbalance, Monod uptake],
    [#sci(R(data, "fv_monod_flux_imbalance"))],
    [#pow10(gate("fv_monod_flux_conservation").limit)],
    [Haptic reaction force against applied load],
    [Relative error #sci_float(gate("ccx_haptic_force_balance").value)],
    [#pct(gate("ccx_haptic_force_balance").limit)%],
    [Ray-matrix tear-lens shift in air],
    [#sci(R(data, "gullstrand_max_err_D"))~D],
    [#gate("jax_abcd_gullstrand_vault_shift").limit~D],
    bottomrule,
  ),
  caption: [Checks of the numerical tools. The reference formulas are Python transcriptions of the Lean definitions. The Runge-Kutta study uses 200, 400, and 800 steps over 8 hours. The Monod flux check compares the flux entering the lens with the flux crossing the tear-cornea interface.],
) <tbl:benchmarks>

#figure(
  table(
    columns: (1.5fr, 1fr, 1fr, 1.1fr),
    inset: (x: 4pt, y: 2.8pt),
    align: (left, center, center, center),
    toprule,
    table.header([*Quantity*], [*Haptic creep \ (µm)*], [*Open-eye surface \ tension (mmHg)*], [*Closed-eye cell-center \ minimum (mmHg)*]),
    midrule,
    [Coarse grid], R(data, "haptic_coarse_um"), R(data, "monod_coarse_mmHg"), R(data, "monod_closed_min_coarse_mmHg"),
    [Medium grid], R(data, "haptic_med_um"), R(data, "monod_med_mmHg"), R(data, "monod_closed_min_med_mmHg"),
    [Fine grid], R(data, "haptic_fine_um"), R(data, "monod_fine_mmHg"), R(data, "monod_closed_min_fine_mmHg"),
    [Richardson extrapolate], R(data, "haptic_extrap_um"), R(data, "monod_extrap_mmHg"), [not monotone],
    [Observed order], R(data, "haptic_obs_order"), R(data, "monod_obs_order"), [none],
    [Asymptotic ratio], R(data, "haptic_asym_ratio"), R(data, "monod_asym_ratio"), [none],
    midrule,
    [Fine-grid GCI (%)], R(data, "haptic_gci_fine_pct"), R(data, "monod_gci_fine_pct"), [none],
    [Medium-grid GCI (%)], R(data, "haptic_gci_med_pct"), R(data, "monod_gci_med_pct"), [none],
    [Medium-to-fine change (%)], [#fixed(100 * data.gci_haptic.rel_change_21, 3)], [#fixed(100 * data.gci_monod.rel_change_21, 4)], R(data, "monod_closed_min_rel21_pct"),
    bottomrule,
  ),
  caption: [Three-grid convergence with refinement ratio 2. The haptic meshes have #data.haptic_rows.map(r => str(r.n_elems)).join(", ", last: ", and ") elements. The oxygen grids have 40, 80, and 160 cells per layer, for the 350 µm lens at a 300 µm vault. GCI is the grid convergence index. Its limits are #pct(gate("ccx_haptic_3mesh_gci").limit)% (haptic) and #pct(gate("fv_monod_3grid_gci").limit)% (open eye). The closed-eye cell-center minimum changes only in the fourth digit but not monotonically, so it has a limit on change (#pct(gate("fv_monod_closed_min_rel21").limit)%) and no GCI.],
) <tbl:mesh>

All oxygen sweeps use the medium grid, and the haptic result uses the fine mesh. Energy arguments make each elastic solution converge monotonically, but they do not guarantee the same for a difference of two solutions. The observed convergence of $s_infinity$ is therefore empirical.

= Results

== Safe-Vault Windows

In the baseline heavy case, the film gap falls from #um(fp.h0_baseline_m) to #R(data, "baseline_final_h_um")~µm in 8 hours, while creep reaches #R(data, "baseline_final_s_um")~µm. The remaining vault is #R(data, "baseline_final_v_um")~µm, just above the floor (@fig:window(a)). The smallest initial vault that clears the floor is approximately $h_(0,"min") =$ #R(data, "h0_min_um")~µm (#fixed(heavy_floor, 2)~µm) for heavy settling and approximately #R(data, "h0_min_ccx_um")~µm (#fixed(creep_floor, 2)~µm) for creep-dominated settling (@fig:window(b)). The rounded display values (#R(data, "h0_min_um") and #R(data, "h0_min_ccx_um")~µm) round slightly below the exact floors, so all crossings and feasibility decisions use full precision.

@tbl:windows gives the window for three lens designs. The thin, highly permeable lens has a linear ceiling of #R(data, "win_250_160_max_um")~µm. This leaves a window of #R(data, "win_250_160_ccx_width_um")~µm when creep dominates and misses by #signed(R(data, "win_250_160_width_um")).trim("−")~µm under heavy settling. The thick, less permeable lens has a negative ceiling, #signed(R(data, "win_450_100_max_um"))~µm. It exceeds the whole resistance budget before any tear layer is added, so no initial vault meets both floors.

#let window_row(label, thickness, dk, bracket) = {
  let ceiling = design(thickness, dk).h0_max_um
  (
    label,
    signed_fixed(ceiling, 1),
    signed_fixed(ceiling - creep_floor, 1),
    signed_fixed(ceiling - heavy_floor, 1),
    [#bracket.first() to #bracket.last()],
  )
}
#figure(
  table(
    columns: (1.5fr, 1fr, 1.15fr, 1.15fr, 1.1fr),
    align: (left, center, center, center, center),
    toprule,
    table.header(
      [*Lens*], [*Linear ceiling \ (µm)*], [*Linear width, \ mostly creep (µm)*], [*Linear width, \ heavy settling (µm)*], [*Monod ceiling \ (µm)*],
    ),
    midrule,
    ..window_row([250 µm, Dk 160], 250, 160, thin_monod),
    ..window_row([350 µm, Dk 120], 350, 120, std_monod),
    ..window_row([450 µm, Dk 100], 450, 100, thick_monod),
    bottomrule,
  ),
  caption: [Open-eye safe-vault windows at the 76 mmHg floor. The width is the linear ceiling minus the smallest initial vault, and a negative width means that no initial vault works. The last column gives the two swept vaults between which the Monod surface tension falls below 76 mmHg. The vault sweep has 50 µm steps.],
) <tbl:windows>

Across all #designs.len() combinations of thickness and permeability, #feasible.len() have a positive window in the creep-dominated case: the 250 µm lens at Dk 140, 160, and 180, and the 350 µm lens at Dk 180. None has one under heavy settling.

This collapse depends on the oxygen criterion. The linear ceiling is equivalent to requiring a combined lens and tear transmissibility of at least $#fixed(ceiling_dkt, 2) times 10^(-9)$, which is the daily-wear criterion itself up to the rounding of $R_c$. If the criterion is instead a surface tension of 76 mmHg and uptake follows the Monod law, the ceilings rise sharply (@tbl:windows). The thin and standard lenses then meet both floors even under heavy settling. The thick lens does so only when creep dominates.

The two criteria agree by construction in the linear model but not in the Monod model. At a combined transmissibility of $#fixed(reference_row.dk_t_eff_units, 1) times 10^(-9)$, the Monod model predicts #fixed(reference_row.monod_p_surf_mmHg, 1)~mmHg at the surface instead of about 76. The window theorem holds for the linear model only, and this study cannot decide which criterion predicts edema.

== Corneal Oxygen Models

@fig:oxygen(a) compares the spatially resolved Monod cornea against the lumped linear model at the same posterior aqueous tension. For the 350 µm, Dk 120 lens at a 300 µm vault in the open eye, the surface tension is #R(data, "monod_open_std_300_mmHg")~mmHg with the spatial Monod model and #R(data, "linear_matched_open_std_300_mmHg")~mmHg with the matched lumped linear model. The zero-base model gives #R(data, "linear_open_std_300_mmHg")~mmHg.

#figure(
  image("figures/fig2_oxygen_convergence.pdf", width: 100%),
  caption: [Corneal oxygen models and grid convergence. (a) Oxygen tension at the corneal surface against tear vault for the spatially resolved Monod cornea (solid) and the lumped linear model at the same aqueous tension (dashed). The dotted line marks 76 mmHg. The closed-eye case uses a more permeable lens than the open-eye case of the same thickness. (b) Relative distance from the Richardson extrapolate on three grids, for the haptic creep amplitude and the open-eye Monod surface tension.],
) <fig:oxygen>

The two models differ most at opposite ends of the sweep:

- *Open eye.* The lumped linear model predicts lower surface oxygen tension across most vaults. For the 250 µm, Dk 160 lens at a 100 µm vault, it predicts higher anterior flux (6.92 versus 4.66 µL/(cm²·h)) and lower surface tension (100.96 versus 118.57 mmHg), a difference of #fixed(open_gap, 2)~mmHg. For the thick lens, the sign reverses at vaults of 450 µm and above.
- *Closed eye.* The lumped linear model overestimates surface oxygen at every vault. The difference reaches #fixed(closed_gap, 2)~mmHg (stored rounded as #R(data, "max_matched_div_mmHg")~mmHg) at #R(data, "max_matched_div_vault_um")~µm, the edge of the sweep, where it is still growing. At low tension, the lumped linear model predicts less anterior oxygen flux into the cornea than the spatially resolved Monod model.

Against the zero-base model, the largest difference is #R(data, "max_complete_div_mmHg")~mmHg, for the thin open-eye lens at #R(data, "max_complete_div_vault_um")~µm. This value mixes the posterior boundary with the corneal diffusion and uptake-law differences and should not be read as the effect of Monod kinetics alone.

In the closed eye (55 mmHg, 350 µm lens, Dk 150, 300 µm vault), Monod uptake gives a surface tension of #R(data, "monod_closed_300_surf_mmHg")~mmHg. The matched linear model gives #R(data, "linear_matched_closed_300_surf_mmHg")~mmHg and the zero-base model #R(data, "linear_closed_300_surf_mmHg")~mmHg. Inside the cornea, the Monod tension falls to #R(data, "monod_closed_300_min_mmHg")~mmHg, below $K_m$. This severe modeled interior hypoxia is invisible to a model that resolves only the surface @harvitt1999 @chhabra2009. The zero-base model nearly matches the surface value and still gives no sign of it.

== Settling Optics

Settling thins the tear lens. @tbl:optics gives the paraxial power change when a 400 µm vault settles by 300 µm. The in-air values follow `gullstrand_vault_shift` with air on both sides of the tear slab, and independent ray matrices reproduce them to within approximately #sci(R(data, "gullstrand_max_err_D"))~D (under $7.4 times 10^(-15)$ D). On the eye, the tears lie between a gas-permeable lens ($n =$ 1.43) and the cornea ($n =$ 1.376). The small index steps reduce the shift by a factor of about #calc.round(optics("steep_keratoconus").df_in_air_lean_D / optics("steep_keratoconus").df_on_eye_interface_jax_D).

#let optics_row(label, case, radii) = {
  let row = optics(case)
  (label, radii, signed_fixed(row.df_in_air_lean_D, 3), signed_fixed(row.df_on_eye_interface_jax_D, 3))
}
#figure(
  table(
    columns: (1.4fr, 1.3fr, 1fr, 1.2fr),
    align: (left, center, center, center),
    toprule,
    table.header([*Cornea*], [*Lens back surface / \ cornea radius (mm)*], [*Tear slab in air \ (D)*], [*Between lens \ and cornea (D)*]),
    midrule,
    ..optics_row([Normal], "normal_cornea", [7.80 / 7.80]),
    ..optics_row([Steep (keratoconus)], "steep_keratoconus", [6.50 / 6.20]),
    ..optics_row([Oblate (post-graft)], "oblate_post_graft", [8.60 / 8.80]),
    bottomrule,
  ),
  caption: [Paraxial change in tear-lens power when the vault settles from 400 to 100 µm. The last column includes only the two tear interfaces and not the rest of the lens or eye.],
) <tbl:optics>

In-air tear-slab formulas must therefore not be used as estimates of clinical over-refraction after settling. That requires a full multi-surface model of the lens on the eye.

= Scope and Limits

@tbl:scope separates what is proved, what is checked numerically, and what still needs bench or clinical validation.

#figure(
  table(
    columns: (1.35in, 1fr),
    inset: (x: 4pt, y: 2.8pt),
    align: left + top,
    toprule,
    table.header([*Evidence layer*], [*Scope and status in this study*]),
    midrule,
    [Mathematically proved \ (Lean 4.12.0)],
    [In `OptoFormalCore`: uniqueness of each settling equation, the two-sided window for linear uptake, and the sign of the in-air tear-lens shift. In `Projects.P03`: agreement with FormalGen's emitted objects, inclusion of the trajectory in the settling domain, and the collapse condition. In the FormalGen artifacts: derivatives, vector-field commutation, trajectory mapping, domains, units, and reference equality.],
    [Numerically checked \ (JAX, SciPy, finite volume, CalculiX)],
    [Settling solvers against closed forms, flux conservation, three-grid convergence of the open-eye surface tension and the haptic creep amplitude, refinement of the closed-eye minimum, the surface-tension difference between the two corneal models, and tear-lens shifts in air and between lens and cornea.],
    [Requires bench or clinical validation],
    [Blink-driven tear exchange, toric and non-uniform landing zones, separate epithelial, stromal, and endothelial uptake, and hyperelastic or poroelastic conjunctiva, none of which the models contain. Corneal edema thresholds and individual settling curves.],
    bottomrule,
  ),
  caption: [Separation of proved mathematics, numerical checks, and physical or clinical assumptions that this study does not validate.],
) <tbl:scope>

*No clinical thresholds.* The study establishes neither human corneal edema thresholds nor the settling curve of any patient. The clearance floor, the 76 mmHg floor, and all settling parameters are inputs. Clinical use requires serial OCT and pachymetry.

*Steady oxygen.* Both uptake models assume steady diffusion at each vault. They ignore the delay with which tissue oxygen follows a slowly changing vault.

*Haptic creep.* The creep amplitude is the difference between two static solutions with assumed moduli and pressure. The creep time $tau$ is also assumed. The model does not simulate viscoelastic flow, curvature of the sclera, or contact with a real haptic. A nonlinear poroelastic model is a natural next step.

*Solver records.* The finite-volume check does not test the integrated corneal uptake, and the historical receipts do not record nonlinear iteration counts. Replaying the preserved solver (`fgo/transport/oxygen_1d.py`) across all 40 Monod sweep cases reaches its 60-iteration cap with last-tested maximum absolute residuals between $7.45 times 10^(-9)$ and $8.94 times 10^(-8)$ (above the $10^(-11)$ stopping tolerance), while reproduced pressures agree with `evidence/results.json` within $7.5 times 10^(-12)$ mmHg. Maximum relative flux imbalance is $5.19 times 10^(-13)$ across the 40 sweep cases (open-eye 250 µm, Dk 160 lens at 50 µm vault) and #sci(R(data, "fv_monod_flux_imbalance")) across the six grid-refinement runs (both well below the #pow10(gate("fv_monod_flux_conservation").limit) gate). The public receipts omit the settling trajectory and the errors of the individual Runge-Kutta runs. @fig:window(a) is therefore drawn from the closed forms.

*Gate history.* All #data.checks.len() numerical gates pass. The release receipt adds three Lean acceptance checks, for #(data.checks.len() + 3) in total. The gates were not preregistered. An internal adversarial review blocked an earlier run on five issues: an unmatched posterior boundary, the wording and scope of the closed-eye result, the use of in-air optics, a FormalGen domain that excluded insertion, and a loosened flux limit. The comparators, gates, drainage coefficient, and domain were then changed, and the study was repeated. The corrected run was replayed but not reviewed a second time. The review record also states that the cited claims were not checked against the full text of the sources.

= Conclusion and Discussion

For monotone settling and linear oxygen uptake, a safe wear day reduces to two checks: clearance at the end and oxygen at the beginning. This turns a question about a whole trajectory into a window for one number, the initial vault.

Whether the window is open depends on three inputs that clinicians rarely know together. Settling sets its lower edge, and the difference between the two scenarios here exceeds 130 µm. Lens thickness and permeability set its upper edge. The oxygen criterion can move that edge by more than 200 µm, enough to reverse the conclusion for a thin lens.

Under the linear criterion, the results are consistent with fitting advice that favors low vaults and thin, highly permeable lenses @michaud2012 @compan2014. The direction of that advice survives the change to Monod uptake, since surface oxygen still falls as the vault or the lens resistance grows. The exact limits do not. A transmissibility limit and a surface-tension limit should therefore not be used interchangeably, and published vault limits should state which one they assume.

The closed-eye result adds a second caution. Close agreement at the corneal surface can still conceal severe modeled interior depletion: at a 300 µm vault, the zero-base linear and Monod surface tensions are nearly identical (about 22 mmHg, both well below the open-eye 76 mmHg reference, with no separate closed-eye acceptance threshold defined here), while the interior cell-center tension falls to #R(data, "monod_closed_300_min_mmHg")~mmHg.

The next step is clinical measurement. We propose a prospective study with serial anterior-segment OCT and corneal pachymetry across standardized lens thicknesses and permeabilities. It would replace the assumed settling parameters with measured ones and test which oxygen criterion tracks corneal swelling.

= Disclosures and Availability

*Availability.* Proofs, simulation code, and receipts are released under Apache-2.0 at #link("https://github.com/hamiltoneyeinc/p03-scleral-settling-oxygen") and on Zenodo (#doi_link("10.5281/zenodo.25332124")\; concept DOI #doi_link("10.5281/zenodo.25052796")). FormalGen is at #link("https://github.com/lamm-mit/FormalGen"). The simulations ran in a network-isolated `bwrap` sandbox with float64 JAX, SciPy, and CalculiX.

*Missing build inputs.* The public tree does not contain everything needed to rebuild the proofs or rerun the simulations. Rebuilding the proofs also requires a Lean project with Mathlib, an `OptoFormalCore` aggregate import module, and FormalGen's `Static` and `Dyn` modules. Rerunning the study also requires the `fgo` package initializers, the modules `fgo.ocularfe.dome`, `fgo.ocularfe.runner`, and `fgo.jaxoptics`, the two FormalGen driver summaries, and the sandbox runner. The study scripts contain fixed local paths. Solver decks and raw solver output are not stored. The axiom audit of `Projects.P03` is in `lean/Projects/P03Audit.lean`. The audit file of the shared library is not public, and `evidence/lean_audit.json` records its result.

*Reproduction.* The figures (Python 3 with `numpy`, `matplotlib`, and the Liberation Sans font) and this document (Typst 0.15.1) can be regenerated from the repository root:

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
```

#set list(tight: true, spacing: 0.32em)
*Version history.* Version 1.1.0 revises the text and figures and leaves the proofs, study code, and receipts of v1.0.0 (#doi_link("10.5281/zenodo.25052797")) unchanged. It corrects or completes the following statements in the v1.0.0 text:

- *Window collapse.* Version 1.0.0 presented the collapse of the thin lens as a property of the design. Its own Monod data show that the collapse depends on the linear criterion. It also gave only one of the #feasible.len() designs that are feasible when creep dominates, and its figure shaded part of the area above the ceiling.
- *Theorem sources.* Of the #R(data, "bridge_p03_theorems") companion theorems, #bridges are bridges and #corollaries is a corollary that uses no FormalGen object. The window, horizon, and uniqueness theorems belong to the shared library. Version 1.0.0 described all of them as bridged to FormalGen.
- *Scope of the proofs.* Uniqueness is proved by two separate theorems with different time domains, not for one coupled system. The change of variables is proved in one direction, and the abstract of v1.0.0 listed its components in the wrong order. The oxygen theorem requires $p_b < p^* < p_e$. The collapse condition is a strict inequality for one given $h_0$. The formula for $h_(0,"min")$ is not a Lean theorem.
- *Corneal oxygen models.* The largest matched difference occurs in the closed eye, where the lumped linear model predicts higher surface oxygen. Version 1.0.0 attributed the matched difference to uptake kinetics alone and invoked saturation to explain the open-eye result. The comparison changes both corneal diffusion and uptake. The 350 µm open- and closed-eye lenses also differ in permeability.
- *Reported errors.* Version 1.0.0 printed two small errors as zero. The Runge-Kutta ratio measures the film gap only, and the reference formulas labeled as exact Lean values are Python transcriptions.
- *Gates.* Version 1.0.0 said that all tolerances were frozen before the solvers ran. Several were set or changed after the review described above. The #pct(gate("ccx_haptic_force_balance").limit)% force-balance limit is written in the study script and not in `expected.json`.
- *Omitted inputs.* Version 1.0.0 did not state the tear permeability, the open-eye oxygen tension, the corneal thickness, the back-surface radius of the steep case, or the oblate case.
- *Softened claims.* Version 1.0.0 said that the results quantitatively explain modern fitting protocols and that the creep amplitude matches OCT settling. The evidence supports consistency only.
- *References.* Version 1.0.0 omitted two authors of the convergence reference @celik2008.

The preserved `evidence/receipt.json` lists a PDF digest (`6e118532...`) that differs from the digest of the released v1.0.0 PDF in `SHA256SUMS` (`c35999e5...`). References use author-year Harvard style with clickable links across all 10 references (eight DOIs, one PubMed URL, and one arXiv URL); historical PMIDs and Dhondt's ISBN are retained as structured metadata in `paper/refs.yml`.

#show bibliography: set text(size: 8.8pt)
#show bibliography: set par(leading: 0.48em, spacing: 0.36em)
#bibliography("refs.yml", style: "harvard-cite-them-right", title: [References])
