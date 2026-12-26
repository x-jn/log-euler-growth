/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform bounds for a nested Volterra recursion

Decay in the flow parameter controls the first integral. Growth in absolute
time controls the term evaluated at parameter zero and the earlier time
`a * t`. Neither estimate divides by the time variable.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane.Picard

def Majorant (B D E r t : ℝ) : ℝ := B * exp (D * (1 - r) + E * |t|)

theorem majorant_nonneg {B : ℝ} (hB : 0 ≤ B) (D E r t : ℝ) :
    0 ≤ Majorant B D E r t := mul_nonneg hB (exp_pos _).le

theorem le_majorant {B D E r : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hr : r ∈ unit) (t : ℝ) : B ≤ Majorant B D E r t := by
  apply le_mul_of_one_le_right hB
  exact one_le_exp (add_nonneg (mul_nonneg hD (sub_nonneg.mpr hr.2))
    (mul_nonneg hE (abs_nonneg _)))

theorem majorant_le {B D E r t : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hr : r ∈ unit) (ht : |t| ≤ 1) : Majorant B D E r t ≤ B * exp (D + E) := by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB
  exact add_le_add (mul_le_of_le_one_right hD (sub_le_self _ hr.1))
    (mul_le_of_le_one_right hE ht)

theorem majorant_parameter_integral {r : ℝ} (hr : r ∈ unit) (B D E t : ℝ) :
    D * (∫ a in Icc r 1, Majorant B D E a t) =
      Majorant B D E r t - Majorant B D E 1 t := by
  have hd (a : ℝ) :
      HasDerivAt (fun x => -Majorant B D E x t) (D * Majorant B D E a t) a := by
    unfold Majorant
    have hh := ((((hasDerivAt_id' a).const_sub 1).const_mul D).add_const (E * |t|)).exp
    exact (hh.const_mul B).neg.congr_deriv (by ring)
  have hc : Continuous (fun a : ℝ => D * Majorant B D E a t) := by
    unfold Majorant
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hc.intervalIntegrable r 1)]
  ring

theorem majorant_time_integral {r : ℝ} (hr : r ∈ unit) (B D E t : ℝ) :
    E * (|t| * ∫ a in Icc r 1, Majorant B D E 0 (a * t)) =
      Majorant B D E 0 t - Majorant B D E 0 (r * t) := by
  let F (a : ℝ) := B * exp (D + E * (a * |t|))
  have he (a : ℝ) (ha : 0 ≤ a) : Majorant B D E 0 (a * t) = F a := by
    simp only [Majorant, sub_zero, mul_one, abs_mul, abs_of_nonneg ha, F]
  have hd (a : ℝ) (ha : a ∈ Ioo r 1) :
      HasDerivAt F (E * (|t| * Majorant B D E 0 (a * t))) a := by
    rw [he a (hr.1.trans ha.1.le)]
    have hh := ((((hasDerivAt_id' a).mul_const |t|).const_mul E).const_add D).exp.const_mul B
    exact hh.congr_deriv (by unfold F; ring)
  have hc : Continuous (fun a : ℝ => E * (|t| * Majorant B D E 0 (a * t))) := by
    unfold Majorant
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (by unfold F; fun_prop)
      hd (hc.intervalIntegrable r 1), ← he 1 zero_le_one, ← he r hr.1, one_mul]

theorem majorant_supersolution {C B D E r t : ℝ} (hC : 1 ≤ C)
    (hB : 2 * C ≤ B) (hD : 4 * C ≤ D) (hE : 4 * C * exp D ≤ E)
    (hr : r ∈ unit) (ht : |t| ≤ 1) :
    C * (1 + |t| * (∫ a in Icc r 1,
      Majorant B D E a t + Majorant B D E 0 (a * t))) ≤ Majorant B D E r t := by
  have hB' : 0 ≤ B := by linarith
  have hD' : 0 ≤ D := by linarith
  have hE' : 0 ≤ E := (by positivity : 0 ≤ 4 * C * exp D).trans hE
  have hbase := le_majorant hB' hD' hE' hr t
  have hi₁ : 0 ≤ ∫ a in Icc r 1, Majorant B D E a t :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => majorant_nonneg hB' _ _ _ _)
  have hi₂ : 0 ≤ ∫ a in Icc r 1, Majorant B D E 0 (a * t) :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => majorant_nonneg hB' _ _ _ _)
  have hf : 4 * C * (|t| * ∫ a in Icc r 1, Majorant B D E a t) ≤ Majorant B D E r t := by
    calc
      _ ≤ D * (|t| * ∫ a in Icc r 1, Majorant B D E a t) :=
        mul_le_mul_of_nonneg_right hD (mul_nonneg (abs_nonneg _) hi₁)
      _ ≤ D * (∫ a in Icc r 1, Majorant B D E a t) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hi₁ ht) hD'
      _ = _ := majorant_parameter_integral hr B D E t
      _ ≤ _ := sub_le_self _ (majorant_nonneg hB' _ _ _ _)
  have hmid : Majorant B D E 0 t ≤ exp D * Majorant B D E r t := by
    unfold Majorant
    rw [mul_left_comm (exp D), ← exp_add, sub_zero, mul_one]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB'
    linarith [mul_nonneg hD' (sub_nonneg.mpr hr.2)]
  have hg : 4 * C * (|t| * ∫ a in Icc r 1, Majorant B D E 0 (a * t)) ≤
      Majorant B D E r t := by
    apply (mul_le_mul_iff_right₀ (exp_pos D)).mp
    calc
      _ = 4 * C * exp D * (|t| * ∫ a in Icc r 1, Majorant B D E 0 (a * t)) := by ring
      _ ≤ E * (|t| * ∫ a in Icc r 1, Majorant B D E 0 (a * t)) :=
        mul_le_mul_of_nonneg_right hE (mul_nonneg (abs_nonneg _) hi₂)
      _ = _ := majorant_time_integral hr B D E t
      _ ≤ Majorant B D E 0 t := sub_le_self _ (majorant_nonneg hB' _ _ _ _)
      _ ≤ _ := hmid
  have hc₁ : Continuous (fun a => Majorant B D E a t) := by unfold Majorant; fun_prop
  have hc₂ : Continuous (fun a => Majorant B D E 0 (a * t)) := by unfold Majorant; fun_prop
  rw [integral_add hc₁.integrableOn_Icc hc₂.integrableOn_Icc]
  linarith

/-- Uniform bound for the scalar recursion. The constants are chosen in order
`D = 4 C`, `E = 4 C exp D`, `B = 2 C`. Their size is independent of the iteration. -/
theorem volterra_bound {Y : ℕ → ℝ → Space → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hn : ∀ n, ∀ r ∈ unit, ∀ p ∈ tube, 0 ≤ Y n r p)
    (h₀ : ∀ r ∈ unit, ∀ p ∈ tube, Y 0 r p ≤ C)
    (hstep : ∀ n r p B D E, r ∈ unit → p ∈ tube → 1 ≤ B → 0 < D → 0 < E →
      (∀ q ∈ unit, ∀ x ∈ tube, Y n q x ≤ Majorant B D E q x.1) →
      Y (n + 1) r p ≤ C * (1 + |p.1| * (∫ a in Icc r 1,
        Majorant B D E a p.1 + Majorant B D E 0 (a * p.1)))) :
    ∃ B' : ℝ, 1 ≤ B' ∧ ∀ n, ∀ r ∈ unit, ∀ p ∈ tube, Y n r p ≤ B' := by
  let D := 4 * C
  let E := 4 * C * exp D
  let B := 2 * C
  have hD : 0 < D := by unfold D; linarith
  have hE : 0 < E := by unfold E; positivity
  have hB : 1 ≤ B := by unfold B; linarith
  have hB₀ := zero_le_one.trans hB
  have hInd (n : ℕ) : ∀ r ∈ unit, ∀ p ∈ tube, Y n r p ∈ Icc 0 (Majorant B D E r p.1) := by
    induction n with
    | zero =>
      intro r hr p hp
      have hCB : C ≤ B := by unfold B; linarith
      exact ⟨hn 0 r hr p hp, (h₀ r hr p hp).trans
        (hCB.trans (le_majorant hB₀ hD.le hE.le hr _))⟩
    | succ n ih =>
      intro r hr p hp
      have hu := hstep n r p B D E hr hp hB hD hE
        (fun q hq x hx => (ih q hq x hx).2)
      exact ⟨hn (n + 1) r hr p hp, hu.trans
        (majorant_supersolution hC le_rfl le_rfl le_rfl hr (abs_lt.mpr hp.1).le)⟩
  refine ⟨B * exp (D + E), one_le_mul_of_one_le_of_one_le hB
    (one_le_exp (add_nonneg hD.le hE.le)), fun n r hr p hp => ?_⟩
  exact (hInd n r hr p hp).2.trans
    (majorant_le hB₀ hD.le hE.le hr (abs_lt.mpr hp.1).le)

end LogEuler.Plane.Picard
