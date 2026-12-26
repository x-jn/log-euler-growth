/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core

/-! A weighted alternative for kernels that need not be integrable at infinity.
Here the norm of a coordinate pair is the maximum norm. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LogEuler.Plane.Picard.Tail

def weightR (R : ℝ) (x : Point) : ℝ := ((1 + ‖x‖ / R)^4)⁻¹

def weight (x : Point) : ℝ := weightR 1 x

def KernelBound (K : Kernel) (M : ℝ) : Prop :=
  AEStronglyMeasurable K volume ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Point,
    Integrable (fun z => weightR R (x-z) * ‖K z‖) ∧
    (∫ z, weightR R (x-z) * ‖K z‖) ≤ M * R

def FieldBound (f : Field) (M : ℝ) : Prop :=
  (∀ x, |f x| ≤ M * weight x) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ M * weight x)

def Close (P : Map) : Prop :=
  ∀ r ∈ unit, ∀ p ∈ tube, ‖P r p - p.2‖ ≤ 1

def Admissible (K : Kernel) (f : Field) (τ M : ℝ) : Prop :=
  KernelBound K M ∧ Rapid f ∧ 0 < τ ∧ 1 ≤ M ∧ FieldBound f M ∧ τ * M^2 ≤ 1/8192

theorem weight_eq (x : Point) : weight x = ((1 + ‖x‖)^4)⁻¹ := by
  simp only [weight,weightR,div_one]

theorem weight_pos (x : Point) : 0 < weight x := by rw [weight_eq]; positivity

theorem weight_le_one (x : Point) : weight x ≤ 1 := by
  rw [weight_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem weight_continuous : Continuous weight := by
  simp_rw [show weight = fun x => ((1 + ‖x‖)^4)⁻¹ from funext weight_eq]
  fun_prop (disch := intros; positivity)

theorem KernelBound.centered {M : ℝ} {K : Kernel} (h : KernelBound K M) (x : Point) :
    Integrable (fun z => weight (x-z) * ‖K z‖) ∧ (∫ z, weight (x-z) * ‖K z‖) ≤ M :=
  ⟨(h.2 1 le_rfl x).1, (h.2 1 le_rfl x).2.trans_eq (mul_one _)⟩

end LogEuler.Plane.Picard.Tail
