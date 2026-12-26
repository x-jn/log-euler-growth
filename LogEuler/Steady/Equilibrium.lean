/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Lower
public import LogEuler.Steady.Order
public import LogEuler.Steady.Regular
public import LogEuler.Steady.Gradient
public import LogEuler.Steady.Cutoff

/-! Smooth bounded equilibria and compact references for the exact single logarithm. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

/-- The equilibrium is bounded on the whole plane. Its velocity is defined by
absolute convolution. The plateau extends to infinity in the first quadrant. -/
def Equilibria : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∃ g : Field,
    Profile g ∧ ContDiff ℝ ∞ g ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ C / r^2) ∧
    (∀ x, Integrable (fun z => g (x-z) • singleKernel z) ∧ fderiv ℝ g x (vel g x) = 0) ∧
    ∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1

theorem fixed_derivative {ε : ℝ} {g : Field}
    (hg : Bdd g) (hu : g = Update ε g) (x : Point) :
    fderiv ℝ g x = (deriv sigmoid (stream g x / ε) * ε⁻¹) • unrot (vel g x) := by
  obtain ⟨hd,hr⟩ := stream_deriv hg
  have hs : Differentiable ℝ sigmoid := by unfold sigmoid; fun_prop
  have h₁ := (hd x).hasFDerivAt.const_smul ε⁻¹
  have h₂ := (hs (ε⁻¹ • stream g x)).hasDerivAt.comp_hasFDerivAt x h₁
  rw [show sigmoid ∘ (ε⁻¹ • stream g) = g from by
    ext z
    rw [Function.comp_apply, Pi.smul_apply,smul_eq_mul, inv_mul_eq_div]
    exact (congrFun hu z).symm] at h₂
  rw [h₂.fderiv,← hr,unrot_rot,show ε⁻¹ • stream g x = ε⁻¹ * stream g x from rfl,inv_mul_eq_div,mul_smul]

theorem equilibria : Equilibria := by
  obtain ⟨b,hb,hq⟩ := fixed_of_lower green_lower
  have hd : ContDiff ℝ ∞ sigmoid := by unfold sigmoid; fun_prop
  have hc : HasCompactSupport (deriv sigmoid) := by
    simpa only [div_one] using sigmoid_tail zero_lt_one
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp hd).2.continuous
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let C := A / b * (‖unrot‖ * (4 * √π))
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro r hr
  obtain ⟨g,hg,hu,hp⟩ := hq r hr
  obtain ⟨hd',hv⟩ := stream_deriv hg.1
  have he := mul_pos hb (pow_pos hr.1 2)
  refine ⟨g,hg,bootstrap he hg.1 hu hd' hv,?_,?_,hp⟩
  · intro x
    rw [fixed_derivative hg.1 hu,norm_smul,norm_mul,norm_inv,Real.norm_eq_abs (b * r^2),
      abs_of_pos he]
    have hK : ‖unrot (vel g x)‖ ≤ ‖unrot‖ * (4*√π) :=
      (unrot.le_opNorm _).trans (mul_le_mul_of_nonneg_left (vel_bound hg.1 x) (norm_nonneg _))
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hA _) (inv_nonneg.mpr he.le)) hK
      (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right 1 C) (sq_nonneg _))
    unfold C
    rw [mul_inv]
    exact le_of_eq (by ring)
  · intro x
    refine ⟨vel_convolution_integrable hg.1 x,?_⟩
    rw [fixed_derivative hg.1 hu]
    change _ * unrot (vel g x) (vel g x) = 0
    rw [unrot_apply,mul_comm (vel g x).2,sub_self,mul_zero]

theorem reference : Reference := by
  obtain ⟨C,hC,he⟩ := equilibria
  refine ⟨C+1,by linarith,fun n δ hδ => ?_⟩
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hp' : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  have hr : 1 / (2:ℝ)^n ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,one_div_le_one_div_of_le zero_lt_one hp |>.trans_eq (by norm_num)⟩
  obtain ⟨g,hg,hd,hb,ha,hp''⟩ := he _ hr
  have heq : C / (1/(2:ℝ)^n)^2 = C * (2:ℝ)^(2*n) := by
    rw [Nat.mul_comm, pow_mul,div_pow,one_pow,one_div,div_inv_eq_mul]
  obtain ⟨A,hA,hf⟩ := truncate (M := C * (2:ℝ)^(2*n))
    (one_le_mul_of_one_le_of_one_le hC hp') hr.1 hr.2 hg hd (fun z => (hb z).trans_eq heq)
    (fun z => (ha z).2) hp'' δ hδ
  refine ⟨A,⟨hA.1,hA.2.1.trans ?_,hA.2.2⟩,hf⟩
  rw [add_mul,one_mul]
  exact add_le_add le_rfl hp'

end LogEuler.Plane.Steady
