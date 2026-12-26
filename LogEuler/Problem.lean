/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Symbol
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open scoped ContDiff
open MeasureTheory Set
namespace LogEuler.Plane

abbrev Point := ℝ × ℝ
abbrev Field := Point → ℝ
abbrev History := ℝ → Field

def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

def Rapid (f : Field) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ a b : ℕ, ∃ C : ℝ, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b f x‖ ≤ C

/-- Real and imaginary parts for the convention exp(-i k·x). -/
def transform (f : Field) (k : Point) : Point :=
  (∫ x, f x * Real.cos (dot k x), ∫ x, -(f x * Real.sin (dot k x)))

/-- Real part of exp(i k·x) i Jk m(|k|) / |k|² times the transformed scalar. -/
def wave (m : ℝ → ℝ) (f : Field) (x k : Point) : Point :=
  let z := transform f k
  (-(z.1 * Real.sin (dot k x) + z.2 * Real.cos (dot k x))) • drift m k

def Velocity (m : ℝ → ℝ) (f : Field) (v : Point → Point) : Prop :=
  Integrable f ∧ (∀ k, Integrable (fun x => f x * Real.cos (dot k x)) ∧
    Integrable (fun x => -(f x * Real.sin (dot k x)))) ∧
  ∀ x, Integrable (wave m f x) ∧ v x = ((2 * Real.pi) ^ 2)⁻¹ • ∫ k, wave m f x k

/-- The scalar has bounded Schwartz seminorms on the closed time slab.
The velocity is not required to decay rapidly. -/
def Closed (m : ℝ → ℝ) (f : Field) (T : ℝ) (θ : History)
    (u : ℝ → Point → Point) : Prop :=
  0 < T ∧ θ 0 = f ∧
  ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
  (∀ a b : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b (θ t) x‖ ≤ C) ∧
  ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (θ t) ∧ Velocity m (θ t) (u t) ∧
    ∀ x, HasDerivWithinAt (fun s => θ s x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 T) t

def Regular (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → ∃ θ u, ∀ T : ℝ, 0 < T → Closed m f T θ u

def Unique (m : ℝ → ℝ) : Prop :=
  ∀ f T θ u η v, Closed m f T θ u → Closed m f T η v →
    ∀ t ∈ Icc 0 T, θ t = η t ∧ u t = v t

def Breakdown (m : ℝ → ℝ) : Prop :=
  ∃ f, Rapid f ∧ ∃ T : ℝ, 0 < T ∧ ∃ θ u,
    (∀ S ∈ Ioo 0 T, Closed m f S θ u) ∧
    (¬ ∃ η v, Closed m f T η v) ∧
    ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ x, M < ‖fderiv ℝ (θ t) x‖

def Local (m : ℝ → ℝ) : Prop :=
  Unique m ∧ ∀ f, Rapid f → ∃ T θ u, Closed m f T θ u

/-- The problem is to select a side, separately at every parameter. -/
def Question (m : ℝ → ℝ) : Prop := Local m ∧ (Regular m ∨ Breakdown m)
def L1 : Prop := Question single
def L2 : Prop := ∀ δ : ℝ, 0 < δ → Question (logPower δ)
def L3 : Prop := ∀ γ : ℝ, 1 < γ → Question (doublePower γ)
end LogEuler.Plane
