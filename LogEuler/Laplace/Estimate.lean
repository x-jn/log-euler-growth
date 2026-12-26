/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Mellin
public import LogEuler.Laplace.Velocity
public import LogEuler.Laplace.DoubleMoment
public import LogEuler.Laplace.LogMoment

/-! Choose a Mellin moment after fixing the ratio of slope to amplitude. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

variable {μ : Measure ℝ} [SFinite μ] {m : ℝ → ℝ} {s : ℝ}

theorem HeatLaw.mellin_bound (hm : HeatLaw m μ) (hs : 0 < s) (h1 : s ≤ 1/2)
    (hi : IntegrableOn (fun q : ℝ => q^((1-s)-1) * (m (√q) / q)) (Ioi 0))
    {B : ℝ} (hb : (∫ q in Ioi (0:ℝ), q^((1-s)-1) * (m (√q) / q)) ≤ B) :
    Integrable (fun h => h^(s-1)) μ ∧ (∫ h, h^(s-1) ∂μ) ≤ B := by
  have ha : 1-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨h,h'⟩ := hm.mellin ha.1 hi
  rw [neg_sub] at h h'
  refine ⟨h,?_⟩
  have hΓ : 1 ≤ Gamma (1-s) := Gamma_one.symm.trans_le
    (Gamma_strictAntiOn_Ioc.antitoneOn ha (by simp) ha.2)
  have hp : 0 ≤ ∫ h, h^(s-1) ∂μ :=
    integral_nonneg_of_ae (hm.1.mono fun _ h => rpow_nonneg h.le _)
  rw [eq_div_iff (Gamma_pos_of_pos ha.1).ne'] at h'
  exact (le_mul_of_one_le_right hp hΓ).trans (h'.trans_le hb)

/-- A statement about the original velocity at one time. -/
def LipEstimate (m P : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point}, Velocity m f u →
    Rapid f → ∀ A M : ℝ, 0 < A → 1 ≤ M → (∀ x, |f x| ≤ A) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ A*M) → ∀ x y, ‖u x - u y‖ ≤ C*A*P (1+log M)*‖x-y‖

/-- A single family of scalar integrals on the positive ray. -/
def MomentEstimate (m P : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∃ s : ℝ, 0 < s ∧ s ≤ 1/2 ∧ 2*s*L ≤ 1 ∧
    IntegrableOn (fun q : ℝ => q^((1-s)-1) * (m (√q) / q)) (Ioi 0) ∧
    (∫ q in Ioi (0:ℝ), q^((1-s)-1) * (m (√q) / q)) ≤ C * P L

theorem HeatLaw.lipEstimate (hm : HeatLaw m μ) {P : ℝ → ℝ} (he : MomentEstimate m P) :
    LipEstimate m P := by
  obtain ⟨C,hC,h⟩ := he
  refine ⟨100 * exp 1 * C, by positivity, ?_⟩
  intro f u hv hf A M hA hM h₀ h₁ x y
  obtain ⟨s,hs,hs',hle,hi,hb⟩ := h (1+log M) (le_add_of_nonneg_right (log_nonneg hM))
  obtain ⟨hj,hj'⟩ := hm.mellin_bound hs hs' hi hb
  have hM' := zero_lt_one.trans_le hM
  have hpow : M^(2*s) ≤ exp 1 := by
    rw [rpow_def_of_pos hM', exp_le_exp]
    linarith
  obtain ⟨ha,ha'⟩ := hv.heat_law hf hm x
  obtain ⟨hd,hd'⟩ := hv.heat_law hf hm y
  rw [ha',hd',← integral_sub ha hd]
  let D := A * ‖x-y‖ * (100 * exp 1)
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∫ t, D * t^(s-1) ∂μ := by
      refine norm_integral_le_of_norm_le (hj.const_mul D) ?_
      filter_upwards [hm.1] with t ht
      refine (sliceV_lip hf hA.le hM h₀ h₁ ht x y).trans ?_
      unfold D
      rw [mul_assoc (A * ‖x-y‖)]
      refine mul_le_mul_of_nonneg_left
        ((heat_min_le_power ht hM' hs.le (by linarith)).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (by norm_num)) (rpow_nonneg ht.le _)
    _ = D * ∫ t, t^(s-1) ∂μ := integral_const_mul _ _
    _ ≤ D * (C * P (1+log M)) := mul_le_mul_of_nonneg_left hj' hD
    _ = _ := by unfold D; ring

private theorem from_profile {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1)
    (P : ℝ → ℝ) (hP : ∀ x, 1 ≤ x → 1 ≤ P x)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → P (a*b) ≤ P a * P b)
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1/2 → s < p →
      let F := fun q : ℝ => q^((1-s)-1) * (m (√q) / q)
      IntegrableOn F (Ioi 0) ∧ (∫ q in Ioi (0:ℝ), F q) ≤ C * (1 / (p-s) + P (1/s))) :
    MomentEstimate m P := by
  obtain ⟨C,hC,hf⟩ := h
  let a := 2/p
  have hA : 1 ≤ a := (le_div_iff₀ hp).mpr (by linarith)
  have ha := zero_lt_one.trans_le hA
  have hp' := hP a hA
  refine ⟨C*(a+P a),by positivity,fun L hL => ?_⟩
  let s := p / (2*L)
  have hL' := zero_lt_one.trans_le hL
  have hs : 0 < s := by unfold s; positivity
  have hh : s ≤ p/2 :=
    div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
  have hs' : s ≤ 1/2 := by linarith
  have hsp : s < p := by linarith
  have hsl : 2*s*L ≤ 1 := by
    rw [show 2*s*L = p by unfold s; field_simp]
    exact h1
  obtain ⟨hi,hb⟩ := hf s hs hs' hsp
  refine ⟨s,hs,hs',hsl,hi,hb.trans ?_⟩
  have hq : 1/(p-s) ≤ a := by
    rw [show a = 1/(p/2) by unfold a; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  rw [show 1/s = a*L by unfold s a; field_simp, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (hq.trans (le_mul_of_one_le_right ha.le (hP L hL))) (hmul a L hA hL))
      (zero_le_one.trans hC)

def logScale (p L : ℝ) : ℝ := L^(1+p)

def doubleScale (L : ℝ) : ℝ := L * (1 + log L)

theorem moment_logPower {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    MomentEstimate (logPower p) (logScale p) := by
  refine from_profile hp hp1 _ ?_ ?_ (logPower_moment hp hp1)
  · exact fun _ hx => one_le_rpow hx (by positivity)
  · exact fun _ _ ha hb => (mul_rpow (zero_le_one.trans ha) (zero_le_one.trans hb)).le

theorem moment_doublePower {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    MomentEstimate (doublePower p) doubleScale := by
  refine from_profile hp hp1 _ ?_ ?_ (doublePower_moment hp hp1)
  · exact fun _ hx => one_le_mul_of_one_le_of_one_le hx (le_add_of_nonneg_right (log_nonneg hx))
  · intro a b ha hb
    have ha' := zero_lt_one.trans_le ha
    have hb' := zero_lt_one.trans_le hb
    unfold doubleScale
    rw [log_mul ha'.ne' hb'.ne']
    linarith only [mul_nonneg (mul_nonneg ha'.le hb'.le) (mul_nonneg (log_nonneg ha) (log_nonneg hb))]

end LogEuler.Plane
