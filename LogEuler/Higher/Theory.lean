/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Kernel
public import LogEuler.Higher.Laws
public import LogEuler.Higher.Mellin
public import LogEuler.Higher.Moment
public import LogEuler.Higher.Recursion
public import LogEuler.Higher.Size
public import LogEuler.Higher.Velocity
public import LogEuler.PowerLocal

/-! Assemble the signed heat profiles without assuming a sign in physical space. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane.Higher

theorem size (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 0 < h → Size (profile n h) h C := by
  induction n with
  | zero =>
    refine ⟨100,by norm_num,fun h hh => ?_⟩
    rw [profile_zero_eq_velocityHeat hh]
    exact ⟨(velocityHeat_l1 hh).1, (velocityHeat_l1 hh).2.trans
      (div_le_div_of_nonneg_right (by norm_num) (sqrt_nonneg _)), velocityHeat_shift hh⟩
  | succ n ih =>
    obtain ⟨C,hC,hs⟩ := ih
    obtain ⟨D,hD,hd⟩ := size_succ n hC
    refine ⟨D,hD,fun h hh => ?_⟩
    rw [funext (profile_succ n hh)]
    exact hd h hh _ ((profile_measurable n).comp
      (measurable_const.prodMk measurable_id)) (hs _ (by positivity))

variable {m P : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] {n : ℕ} {p : ℝ}

theorem Law.theory (hm : Law n m μ) (hb : SymbolBound m)
    (hi : IntegrableOn (fun q : ℝ => q^((1-1/2:ℝ)-1) * (m (√q) / q)) (Ioi 0)) :
    Local m ∧ Lifespan m := by
  obtain ⟨C,hC,hs⟩ := size n
  have hq := (hm.mellin_bound (s := 1/2) (by norm_num) le_rfl hi le_rfl).1
  obtain ⟨hi',hk⟩ := kernel_l1 hC (profile_measurable n) hs hm hq
  have hr : Represents (kernel n μ) m := by
    intro f hf
    obtain ⟨u,hv,_⟩ := hf.moments.existsUnique_velocity_of_bound hb hf.integrable
    have he : u = fun x => ∫ z, f (x-z) • kernel n μ z := funext fun x =>
      (velocity hv hf hm x).2.trans (hk hf x)
    rw [← he]
    exact hv
  exact ⟨hr.localTheory hi',hr.lifespan hi'⟩

theorem Law.lipEstimate (hm : Law n m μ) (he : MomentEstimate m P) :
    LipEstimate m P := by
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨K,hK,hw⟩ := size n
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K*100 * exp 1 * (2*C), by positivity, ?_⟩
  intro f u hv hf A M hA hM h₀ h₁ x y
  obtain ⟨s,hs,hs',hle,hi,hb⟩ := h (1+log M) (le_add_of_nonneg_right (log_nonneg hM))
  obtain ⟨hj,hj'⟩ := hm.mellin_bound hs hs' hi hb
  have hM' := zero_lt_one.trans_le hM
  have hpow : M^(2*s) ≤ exp 1 := by
    rw [rpow_def_of_pos hM', exp_le_exp]
    linarith
  obtain ⟨ha,ha'⟩ := velocity hv hf hm x
  obtain ⟨hd,hd'⟩ := velocity hv hf hm y
  rw [ha',hd',← integral_sub ha hd]
  let D := A * ‖x-y‖ * (K * (100 * exp 1))
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∫ t, D * t^(s-1) ∂μ := by
      refine norm_integral_le_of_norm_le (hj.const_mul D) ?_
      filter_upwards [hm.1] with t ht
      refine (slice_lip hK hw hf hA.le hM h₀ h₁ ht x y).trans ?_
      unfold D
      rw [mul_assoc (A * ‖x-y‖), mul_assoc K]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((heat_min_le_power ht hM' hs.le (by linarith)).trans ?_) hK'.le) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (by norm_num)) (rpow_nonneg ht.le _)
    _ = D * ∫ t, t^(s-1) ∂μ := integral_const_mul _ _
    _ ≤ D * (2 * (C * P (1+log M))) := mul_le_mul_of_nonneg_left hj' hD
    _ = _ := by unfold D; ring

theorem log_moment (hp : 0 < p) : MomentEstimate (logPower p) (logScale p) := by
  rcases le_or_gt p 1 with hp' | hp'
  · exact moment_logPower hp hp'
  refine ⟨2 + (2*(1+p))^(1+p),by positivity,fun L hL => ?_⟩
  have hL' := zero_lt_one.trans_le hL
  let s := 1/(2*L)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  obtain ⟨hi,hb⟩ := logPower_moment_estimate hs (by linarith : s < p)
  refine ⟨s,hs,hs',le_of_eq (by unfold s; field_simp),hi,hb.trans ?_⟩
  have ht : 1/(p-s) ≤ 2 := (div_le_iff₀ (by linarith : 0 < p-s)).mpr (by linarith)
  rw [show (1+p)/s = 2*(1+p)*L by unfold s; field_simp,
    mul_rpow (by positivity) hL'.le, add_mul]
  exact add_le_add (ht.trans (le_mul_of_one_le_right (by norm_num)
    (one_le_rpow hL (by positivity)))) le_rfl

end LogEuler.Plane.Higher
