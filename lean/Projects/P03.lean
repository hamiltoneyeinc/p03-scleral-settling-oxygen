import OptoFormalCore
import Projects.P03DynCert
import Projects.P03O2Cert

namespace Projects.P03

open OptoFormalCore

/-
Direct bridges to unmodified upstream FormalGen (84c9d2a5) certificates:
  P03DynFG (continuous_chain / Dyn.lean):
    O0: c0 = kappa (1/(m^2*s)), c1 = s_inf (m), c2 = tau (s)
    O1: c0 = h (m), c1 = s (m)
    O2: c0 = d (m), c1 = w (1/m^2)
    Candidate p x = ⟨p.c1 - x.c1, 1 / x.c0^2⟩
    Generated.obj0.dom x ↔ (1/100000 < x 0 ∧ x 0 < 1/500) ∧ (-1/100000 < x 1 ∧ x 1 < 1/2000)
  P03O2FG (static_maps / Static.lean):
    O0: c0 = DkL (m^2/(s*Pa)), c1 = DkT (m^2/(s*Pa)), c2 = Rc ((s*Pa)/m), c3 = nT (1)
    O1: c0 = F1 (1/m), c1 = F2 (1/m), c2 = pb (Pa), c3 = pe (Pa), c4 = tL (m), c5 = v (m)
    O4: c0 = F_tear (1/m), c1 = p_s (Pa)
-/

/-- Bridge 1a (All-Time Dynamical Coordinate Identity): Evaluating FormalGen's emitted
    continuous_chain Candidate map along OptoFormalCore's coupled Stefan + Kelvin-Voigt
    trajectories (stefanGap, conjSettle) produces the exact integrable evolution
    d(t) = s_inf * exp(-t / tau) and w(t) = 1 / h0^2 + 2 * kappa * t for all t >= 0. -/
theorem bridge_p03_dyn_conjugacy_matches_core
    (p : P03DynFG.LeanStaticComposition.O0) (h0 t : ℝ)
    (hh0 : 0 < h0) (hκ : 0 ≤ p.c0) (ht : 0 ≤ t) :
    let x_t : P03DynFG.LeanStaticComposition.O1 :=
      ⟨stefanGap h0 p.c0 t, conjSettle p.c1 p.c2 t⟩
    (P03DynFG.LeanStaticComposition.Candidate p x_t).c0 = p.c1 * Real.exp (-t / p.c2) ∧
    (P03DynFG.LeanStaticComposition.Candidate p x_t).c1 = 1 / h0 ^ 2 + 2 * p.c0 * t := by
  dsimp only [P03DynFG.LeanStaticComposition.Candidate, P03DynFG.LeanStaticComposition.map_0,
    stefanGap, conjSettle]
  constructor
  · ring
  · have hrad : 0 < 1 + 2 * p.c0 * h0 ^ 2 * t := by positivity
    rw [div_pow, Real.sq_sqrt hrad.le, one_div_div]
    field_simp [hh0.ne']
    ring

/-- Bridge 1b (Certified Dynamical Domain Membership Across [0, T], Including t = 0):
    For any valid FormalGen dynamical parameters with s_inf < 5e-4, initial gap h0 < 2e-3,
    and horizon gap stefanGap h0 p0 T > 1e-5, the entire coupled OptoFormalCore trajectory
    t ↦ (stefanGap h0 p0 t, conjSettle p1 p2 t) stays strictly inside FormalGen's certified
    Dyn.lean domain (P03DynFG.Generated.obj0 ...).dom for every t ∈ [0, T], including insertion t = 0
    where s(0) = 0. -/
theorem bridge_p03_trajectory_in_dyn_domain
    (p0 p1 p2 h0 T : ℝ)
    (hpp0 : (1 : ℝ) ≤ p0 ∧ p0 ≤ (100000 : ℝ))
    (hpp1 : (1 / 100000 : ℝ) ≤ p1 ∧ p1 ≤ (1 / 2000 : ℝ))
    (hpp2 : (60 : ℝ) ≤ p2 ∧ p2 ≤ (86400 : ℝ))
    (hposp0 : 0 < p0) (hposp1 : 0 < p1) (hposp2 : 0 < p2)
    (hpc0 : p0 > 0) (hpc1 : p1 > 0) (hpc2 : p2 > 0)
    (hh0_pos : 0 < h0) (hh0_ub : h0 < 1 / 500)
    (hT : 0 ≤ T) (hT_lb : (1 / 100000 : ℝ) < stefanGap h0 p0 T)
    (hs_strict : p1 < 1 / 2000) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (P03DynFG.Generated.obj0 p0 p1 p2 hpp0 hpp1 hpp2 hposp0 hposp1 hposp2 hpc0 hpc1 hpc2).dom
        (fun j => match j.val with | 0 => stefanGap h0 p0 t | _ => conjSettle p1 p2 t) := by
  intro t ht
  have hanti := (stefanGap_pos_and_anti h0 p0 hh0_pos hposp0.le).2.1
  have h_lb : stefanGap h0 p0 T ≤ stefanGap h0 p0 t := hanti ht.1 hT ht.2
  have h_ub : stefanGap h0 p0 t ≤ stefanGap h0 p0 0 := hanti le_rfl ht.1 ht.1
  have h0_eq : stefanGap h0 p0 0 = h0 := by simp [stefanGap]
  have hs_bnd := (conjSettle_bounds_and_mono p1 p2 hposp1.le hposp2).1 t ht.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (1 / 100000 : ℝ) < stefanGap h0 p0 t; linarith
  · change stefanGap h0 p0 t < (1 / 500 : ℝ); linarith
  · change (-1 / 100000 : ℝ) < conjSettle p1 p2 t; linarith [hs_bnd.1]
  · change conjSettle p1 p2 t < (1 / 2000 : ℝ); linarith [hs_bnd.2]

/-- Bridge 2 (Static Oxygen + Gullstrand Identity Bridge): Directly on FormalGen's emitted
    3-map static_maps Candidate object, both outputs identically equal OptoFormalCore's
    gullstrandPower and cornealPo2(extRes). -/
theorem bridge_p03_o2_candidate_matches_core
    (p : P03O2FG.LeanStaticComposition.O0) (x : P03O2FG.LeanStaticComposition.O1) :
    (P03O2FG.LeanStaticComposition.Candidate p x).c0 =
      gullstrandPower x.c0 x.c1 x.c5 p.c3 ∧
    (P03O2FG.LeanStaticComposition.Candidate p x).c1 =
      cornealPo2 x.c3 x.c2 (extRes x.c4 p.c0 x.c5 p.c1) p.c2 := by
  constructor <;> rfl

/-- Bridge 3 (Oxygen Floor Equivalence on FormalGen Candidate): For any valid FormalGen
    parameters and state, FormalGen's emitted corneal surface tension satisfies p_s >= p_star
    if and only if external resistance Re <= Rc * (pe - p_star) / (p_star - pb). -/
theorem bridge_p03_o2_floor_iff
    (p : P03O2FG.LeanStaticComposition.O0) (x : P03O2FG.LeanStaticComposition.O1)
    (p_star : ℝ)
    (hp : P03O2FG.LeanStaticComposition.ValidParameters p)
    (hx : P03O2FG.LeanStaticComposition.ValidO1 p x)
    (hp1 : x.c2 < p_star) (hp2 : p_star < x.c3) :
    p_star ≤ (P03O2FG.LeanStaticComposition.Candidate p x).c1 ↔
      extRes x.c4 p.c0 x.c5 p.c1 ≤ p.c2 * (x.c3 - p_star) / (p_star - x.c2) := by
  rw [(bridge_p03_o2_candidate_matches_core p x).2]
  simp only [P03O2FG.LeanStaticComposition.ValidParameters, P03O2FG.LeanStaticComposition.ValidO1] at hp hx
  norm_num at hp hx
  have hRe : 0 < extRes x.c4 p.c0 x.c5 p.c1 := by
    unfold extRes
    exact add_pos_of_pos_of_nonneg (div_pos (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  have hRc : 0 < p.c2 := by linarith
  exact oxygen_floor_iff x.c3 x.c2 p_star (extRes x.c4 p.c0 x.c5 p.c1) p.c2 hp1 hp2 hRe hRc

/-- Bridge 4 (Gullstrand In-Air Tear-Slab Shift on FormalGen Candidate): Reducing post-lens
    tear vault from v1 to v2 < v1 on any in-air tear slab with F1 * F2 < 0 strictly reduces
    FormalGen's emitted thick tear-slab equivalent optical power. -/
theorem bridge_p03_settling_power_shift_neg
    (p : P03O2FG.LeanStaticComposition.O0)
    (x1 x2 : P03O2FG.LeanStaticComposition.O1)
    (hn : 0 < p.c3) (hF1 : x2.c0 = x1.c0) (hF2 : x2.c1 = x1.c1)
    (hprod : x1.c0 * x1.c1 < 0) (hv : x2.c5 < x1.c5) :
    (P03O2FG.LeanStaticComposition.Candidate p x2).c0 -
      (P03O2FG.LeanStaticComposition.Candidate p x1).c0 < 0 := by
  rw [(bridge_p03_o2_candidate_matches_core p x2).1, (bridge_p03_o2_candidate_matches_core p x1).1,
    hF1, hF2]
  exact gullstrand_vault_shift_neg x1.c0 x1.c1 x1.c5 x2.c5 p.c3 hn hprod hv

/-- Corollary 1 (Safe-Vault Window Collapse Theorem): Directly invoking OptoFormalCore's
    safe_vault_window_iff, if the total settling drop Δv(T) = h0 - vault(T) exceeds the
    oxygen-to-clearance margin v_max - v_min, then NO trajectory with initial vault h0 can
    simultaneously maintain apical clearance v(t) >= v_min and anterior oxygenation
    p_s(t) >= p_star across [0, T]. -/
theorem corollary_safe_vault_window_collapse
    (h0 κ s_inf τ T v_min tL DkL DkT pe pb p_star Rc : ℝ)
    (hh0 : 0 < h0) (hκ : 0 ≤ κ) (hs : 0 ≤ s_inf) (hτ : 0 < τ) (hT : 0 ≤ T)
    (hmin : 0 ≤ v_min) (htL : 0 < tL) (hDkL : 0 < DkL) (hDkT : 0 < DkT)
    (hp1 : pb < p_star) (hp2 : p_star < pe) (hRc : 0 < Rc)
    (hcollapse : DkT * (Rc * (pe - p_star) / (p_star - pb) - tL / DkL) - v_min <
      h0 - vault h0 κ s_inf τ T) :
    ¬ (∀ t, 0 ≤ t → t ≤ T →
      v_min ≤ vault h0 κ s_inf τ t ∧
        p_star ≤ cornealPo2 pe pb (extRes tL DkL (vault h0 κ s_inf τ t) DkT) Rc) := by
  have hwin := safe_vault_window_iff h0 κ s_inf τ T v_min tL DkL DkT pe pb p_star Rc
    hh0 hκ hs hτ hT hmin htL hDkL hDkT hp1 hp2 hRc
  dsimp only at hwin
  rw [hwin]
  have hv0 : vault h0 κ s_inf τ 0 = h0 := by
    simp [vault, stefanGap, conjSettle]
  rw [hv0]
  rintro ⟨hclear, hcap⟩
  linarith

end Projects.P03
