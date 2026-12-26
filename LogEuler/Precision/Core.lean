/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Main

/-! A prescribed initial slope and simultaneous bounds on both sides of the exponential curve. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

def Residual (g : Field) (x : Point) : ℝ := fderiv ℝ g x (vel g x)

def Control (A : Field) (K H δ : ℝ) : Prop :=
  Flat A K δ ∧ (∀ x y, ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ H * ‖x-y‖) ∧
    ∀ x y, |Residual A x - Residual A y| ≤ δ * ‖x-y‖

def Backgrounds : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∃ H : ℝ, 1 ≤ H ∧ ∀ δ : ℝ, 0 < δ →
    ∃ A : Field, Control A (C * (2:ℝ)^(2*n)) H δ ∧
      ∀ z : Point, 1 / (2:ℝ)^n ≤ z.1 → z.1 ≤ 1 →
        1 / (2:ℝ)^n ≤ z.2 → z.2 ≤ 1 → A z = 1

def Marker (w : Field) : Prop :=
  Rapid w ∧ HasCompactSupport w ∧ OddOdd w ∧ agrees w ∧ slope w ≤ 1 ∧
    ∃ b : ℝ, 0 < b ∧ fderiv ℝ w (0,b) (1,0) = 1

def Implant : Prop :=
  ∀ {A : Field} {M δ r : ℝ}, Datum A → 0 < M → slope A ≤ M/2 → 0 < δ → 0 < r →
    ∃ f : Field, Datum f ∧ slope f = M ∧ (∀ x, |f x - A x| ≤ δ) ∧
      (∀ x, r ≤ ‖x‖ → f x = A x) ∧
      ∃ b ∈ Ioo (0:ℝ) r, fderiv ℝ f (0,b) (1,0) = M

def GlobalLip (u : ℝ → Point → Point) (S L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖

def LocalLip (u : ℝ → Point → Point) (S R L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ R → ∀ y : Point, ‖y‖ ≤ R →
    ‖u t x - u t y‖ ≤ L * ‖x-y‖

def Compress (u : ℝ → Point → Point) (S R d : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ R → d ≤ -(fderiv ℝ (u t) x (1,0)).1

def Forcing (A : Field) (u : ℝ → Point → Point) (S a : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x y,
    |fderiv ℝ A x (u t x) - fderiv ℝ A y (u t y)| ≤ a * ‖x-y‖

def ExactSlabs : Prop :=
  ∃ c C M₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ exp 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    ∃ d ∈ Icc (c * log M ^ 2) (C * log M ^ 2),
    ∀ S ε : ℝ, 0 < S → 0 < ε →
      ∃ f θ u, Datum f ∧ slope f = M ∧ Closed single f S θ u ∧ Quiet ε S θ u ∧
        ∀ t ∈ Icc 0 S, |-(fderiv ℝ (u t) 0 (1,0)).1 - d| ≤ ε ∧
          M * exp ((d-ε)*t) ≤ slope (θ t) ∧ slope (θ t) ≤ M * exp ((d+ε)*t)

end LogEuler.Plane.Precision
