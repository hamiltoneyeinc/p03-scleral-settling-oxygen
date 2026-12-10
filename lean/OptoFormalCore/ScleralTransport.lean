import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace OptoFormalCore

noncomputable section

def stefanGap (h0 κ t : ℝ) : ℝ := h0 / Real.sqrt (1 + 2 * κ * h0 ^ 2 * t)

private theorem stefan_radicand_pos (h0 : ℝ) {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    0 < 1 + 2 * κ * h0 ^ 2 * t := by positivity

theorem stefanGap_hasDerivAt (h0 κ t : ℝ) (_hh0 : 0 < h0) (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    HasDerivAt (stefanGap h0 κ) (-κ * (stefanGap h0 κ t) ^ 3) t := by
  have hr := stefan_radicand_pos h0 hκ ht
  have hs := (Real.sqrt_pos.2 hr).ne'
  have hlin : HasDerivAt (fun x : ℝ => 1 + 2 * κ * h0 ^ 2 * x) (2 * κ * h0 ^ 2) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 * κ * h0 ^ 2)).const_add 1
  unfold stefanGap
  convert ((hlin.sqrt hr.ne').inv hs).const_mul h0 using 1
  have hs3 (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 3 = x * Real.sqrt x := by
    calc
      _ = Real.sqrt x ^ 2 * Real.sqrt x := by ring
      _ = _ := by rw [Real.sq_sqrt hx]
  field_simp [hs]
  ring_nf
  rw [hs3 _ (by positivity)]
  ring

theorem stefanGap_pos_and_anti (h0 κ : ℝ) (hh0 : 0 < h0) (hκ : 0 ≤ κ) :
    (∀ t, 0 ≤ t → 0 < stefanGap h0 κ t) ∧
      AntitoneOn (stefanGap h0 κ) (Set.Ici 0) ∧
      (0 < κ → StrictAntiOn (stefanGap h0 κ) (Set.Ici 0)) := by
  have hrad {a b : ℝ} (hab : a ≤ b) :
      1 + 2 * κ * h0 ^ 2 * a ≤ 1 + 2 * κ * h0 ^ 2 * b :=
    add_le_add_left (mul_le_mul_of_nonneg_left hab (by positivity)) _
  refine ⟨fun t ht => div_pos hh0 (Real.sqrt_pos.2 (stefan_radicand_pos h0 hκ ht)), ?_, ?_⟩
  · intro a ha b _ hab
    simpa only [stefanGap, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.sqrt_pos.2 (stefan_radicand_pos h0 hκ ha))
        (Real.sqrt_le_sqrt (hrad hab))) hh0.le
  · intro hκ' a ha b _ hab
    have hlt : 1 + 2 * κ * h0 ^ 2 * a < 1 + 2 * κ * h0 ^ 2 * b :=
      add_lt_add_left (mul_lt_mul_of_pos_left hab (by positivity)) _
    have hra := stefan_radicand_pos h0 hκ ha
    simpa only [stefanGap, div_eq_mul_inv, one_mul] using mul_lt_mul_of_pos_left
      (one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hra) (Real.sqrt_lt_sqrt hra.le hlt)) hh0

theorem stefanGap_unique (h : ℝ → ℝ) (h0 κ T : ℝ)
    (hh0 : 0 < h0) (hκ : 0 ≤ κ) (_hT : 0 ≤ T) (hinit : h 0 = h0)
    (hh : ∀ t ∈ Set.Icc 0 T, 0 < h t ∧ HasDerivAt h (-κ * (h t) ^ 3) t) :
    Set.EqOn h (stefanGap h0 κ) (Set.Icc 0 T) := by
  let g := fun t => ((h t) ^ 2)⁻¹ - 2 * κ * t
  have hg (x : ℝ) (hx : x ∈ Set.Icc 0 T) : HasDerivAt g 0 x := by
    have hn := (hh x hx).1.ne'
    have hlin := (hasDerivAt_id' x).const_mul (2 * κ)
    convert (((hh x hx).2.pow 2).inv (pow_ne_zero 2 hn)).sub hlin using 1
    push_cast
    simp only [Nat.reduceSub, pow_one, mul_one]
    field_simp [hn]
    ring
  intro t ht
  have hconst := constant_of_has_deriv_right_zero
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) t ht
  have hp := (hh t ht).1
  have hr := stefan_radicand_pos h0 hκ ht.1
  simp only [g, hinit, mul_zero, sub_zero, inv_eq_one_div] at hconst
  have hsq : h t ^ 2 = (stefanGap h0 κ t) ^ 2 := by
    unfold stefanGap
    rw [div_pow, Real.sq_sqrt hr.le, eq_div_iff hr.ne']
    field_simp [hp.ne', hh0.ne'] at hconst
    linear_combination -hconst
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hEq
  · exact hEq
  · have hpos := (stefanGap_pos_and_anti h0 κ hh0 hκ).1 t ht.1
    linarith

def conjSettle (s_inf τ t : ℝ) : ℝ := s_inf * (1 - Real.exp (-t / τ))

theorem conjSettle_hasDerivAt (s_inf τ t : ℝ) (hτ : 0 < τ) :
    HasDerivAt (conjSettle s_inf τ) ((s_inf - conjSettle s_inf τ t) / τ) t := by
  have hexp := ((hasDerivAt_id' t).neg.div_const τ).exp
  unfold conjSettle
  convert (hexp.const_sub 1).const_mul s_inf using 1
  field_simp [hτ.ne']
  ring

theorem conjSettle_unique (s : ℝ → ℝ) (s_inf τ : ℝ) (hτ : 0 < τ) (h0 : s 0 = 0)
    (hs : ∀ t, HasDerivAt s ((s_inf - s t) / τ) t) :
    s = conjSettle s_inf τ := by
  let g := fun t => (s_inf - s t) * Real.exp (t / τ)
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    convert ((hs x).const_sub s_inf).mul ((hasDerivAt_id' x).div_const τ).exp using 1
    field_simp [hτ.ne']
    ring
  funext t
  have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv) t 0
  simp only [g, h0, sub_zero, zero_div, Real.exp_zero, mul_one] at hconst
  have he := (eq_div_iff (Real.exp_pos (t / τ)).ne').mpr hconst
  rw [conjSettle, neg_div, Real.exp_neg, mul_sub, mul_one, ← div_eq_mul_inv, ← he]
  ring

theorem conjSettle_bounds_and_mono (s_inf τ : ℝ) (hs : 0 ≤ s_inf) (hτ : 0 < τ) :
    (∀ t, 0 ≤ t → 0 ≤ conjSettle s_inf τ t ∧ conjSettle s_inf τ t ≤ s_inf) ∧
      Monotone (conjSettle s_inf τ) := by
  constructor
  · intro t ht
    have he : Real.exp (-t / τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hτ.le)
    exact ⟨mul_nonneg hs (sub_nonneg.mpr he), by
      unfold conjSettle
      simpa using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (Real.exp_pos (-t / τ)).le) hs⟩
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hab) hτ.le)) 1) hs

def vault (h0 κ s_inf τ t : ℝ) : ℝ := stefanGap h0 κ t - conjSettle s_inf τ t

private theorem vault_antitone (h0 κ s_inf τ : ℝ)
    (hh0 : 0 < h0) (hκ : 0 ≤ κ) (hs : 0 ≤ s_inf) (hτ : 0 < τ) :
    AntitoneOn (vault h0 κ s_inf τ) (Set.Ici 0) := by
  intro a ha b hb hab
  exact sub_le_sub ((stefanGap_pos_and_anti h0 κ hh0 hκ).2.1 ha hb hab)
    ((conjSettle_bounds_and_mono s_inf τ hs hτ).2 hab)

theorem vault_horizon_iff (h0 κ s_inf τ T v_min : ℝ)
    (hh0 : 0 < h0) (hκ : 0 ≤ κ) (hs : 0 ≤ s_inf) (hτ : 0 < τ) (hT : 0 ≤ T) :
    (∀ t, 0 ≤ t → t ≤ T → v_min ≤ vault h0 κ s_inf τ t) ↔
      v_min ≤ vault h0 κ s_inf τ T :=
  ⟨fun h => h T hT le_rfl, fun h _ ht htT =>
    h.trans (vault_antitone h0 κ s_inf τ hh0 hκ hs hτ ht hT htT)⟩

def extRes (tL DkL v DkT : ℝ) : ℝ := tL / DkL + v / DkT

def o2Flux (pe pb Re Rc : ℝ) : ℝ := (pe - pb) / (Re + Rc)

def cornealPo2 (pe pb Re Rc : ℝ) : ℝ := pb + o2Flux pe pb Re Rc * Rc

theorem cornealPo2_flux_continuity (pe pb Re Rc : ℝ) (hRe : 0 < Re) (hRc : 0 < Rc) :
    o2Flux pe pb Re Rc = (pe - cornealPo2 pe pb Re Rc) / Re := by
  unfold cornealPo2 o2Flux
  field_simp [hRe.ne', (add_pos hRe hRc).ne']
  ring

theorem oxygen_floor_iff (pe pb p_star Re Rc : ℝ)
    (hp1 : pb < p_star) (_hp2 : p_star < pe) (hRe : 0 < Re) (hRc : 0 < Rc) :
    p_star ≤ cornealPo2 pe pb Re Rc ↔ Re ≤ Rc * (pe - p_star) / (p_star - pb) := by
  have h : p_star ≤ cornealPo2 pe pb Re Rc ↔ p_star - pb ≤ (pe - pb) * Rc / (Re + Rc) := by
    unfold cornealPo2 o2Flux
    rw [div_mul_eq_mul_div]
    constructor <;> intro h <;> linarith only [h]
  rw [h, le_div_iff₀ (add_pos hRe hRc), le_div_iff₀ (sub_pos.mpr hp1)]
  constructor <;> intro h <;> linarith only [h]

theorem cornealPo2_settling_mono (pe pb Rc tL DkL DkT v1 v2 : ℝ)
    (hp : pb ≤ pe) (hRc : 0 < Rc) (hDkT : 0 < DkT)
    (hRe : 0 < extRes tL DkL v2 DkT) (hv : v2 ≤ v1) :
    cornealPo2 pe pb (extRes tL DkL v1 DkT) Rc ≤
      cornealPo2 pe pb (extRes tL DkL v2 DkT) Rc := by
  have h : extRes tL DkL v2 DkT ≤ extRes tL DkL v1 DkT :=
    add_le_add_left (div_le_div_of_nonneg_right hv hDkT.le) _
  have hd := one_div_le_one_div_of_le (add_pos hRe hRc) (add_le_add_right h Rc)
  simpa only [cornealPo2, o2Flux, div_eq_mul_inv, one_mul] using
    add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hp)) hRc.le) _

theorem safe_vault_window_iff (h0 κ s_inf τ T v_min tL DkL DkT pe pb p_star Rc : ℝ)
    (hh0 : 0 < h0) (hκ : 0 ≤ κ) (hs : 0 ≤ s_inf) (hτ : 0 < τ) (hT : 0 ≤ T)
    (hmin : 0 ≤ v_min) (htL : 0 < tL) (hDkL : 0 < DkL) (hDkT : 0 < DkT)
    (hp1 : pb < p_star) (hp2 : p_star < pe) (hRc : 0 < Rc) :
    let v := vault h0 κ s_inf τ
    (∀ t, 0 ≤ t → t ≤ T →
      v_min ≤ v t ∧ p_star ≤ cornealPo2 pe pb (extRes tL DkL (v t) DkT) Rc) ↔
      v_min ≤ v T ∧ v 0 ≤ DkT * (Rc * (pe - p_star) / (p_star - pb) - tL / DkL) := by
  dsimp only
  let v := vault h0 κ s_inf τ
  have hRe (t : ℝ) (ht : v_min ≤ v t) : 0 < extRes tL DkL (v t) DkT :=
    add_pos_of_pos_of_nonneg (div_pos htL hDkL) (div_nonneg (hmin.trans ht) hDkT.le)
  have hclear := vault_horizon_iff h0 κ s_inf τ T v_min hh0 hκ hs hτ hT
  have hcap (h : v_min ≤ v 0) :
      p_star ≤ cornealPo2 pe pb (extRes tL DkL (v 0) DkT) Rc ↔
        v 0 ≤ DkT * (Rc * (pe - p_star) / (p_star - pb) - tL / DkL) := by
    rw [oxygen_floor_iff pe pb p_star _ Rc hp1 hp2 (hRe 0 h) hRc]
    unfold extRes
    rw [mul_comm DkT, ← div_le_iff₀ hDkT]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    have h0 := h 0 le_rfl hT
    exact ⟨(h T hT le_rfl).1, (hcap h0.1).mp h0.2⟩
  · rintro ⟨hclearT, hcap0⟩ t ht htT
    have htclear := hclear.mpr hclearT t ht htT
    have hO0 := (hcap (hclear.mpr hclearT 0 le_rfl hT)).mpr hcap0
    have hv := vault_antitone h0 κ s_inf τ hh0 hκ hs hτ (Set.mem_Ici.mpr le_rfl) ht ht
    exact ⟨htclear, hO0.trans (cornealPo2_settling_mono pe pb Rc tL DkL DkT (v 0) (v t)
      ((hp1.trans hp2).le) hRc hDkT (hRe t htclear) hv)⟩

end
end OptoFormalCore
