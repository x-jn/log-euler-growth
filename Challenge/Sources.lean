/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Challenge.Scales

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler
namespace Plane

namespace Feed

/-- Reflection of a displacement along the longer side. -/
def turn (b : Bool) (z : Point) : Point :=
  if b then (-z.1,z.2) else (z.1,-z.2)

/-- Sign giving compression of the shorter side. -/
def orientation (b : Bool) : ℝ := if b then -1 else 1

/-- The endpoint and its paired difference both contribute in the required direction. -/
def wing (g : Field) (w : Point) (b : Bool) (η H R h : ℝ) : Set Point :=
  {z | ‖z‖ ≤ R / 2 ∧ ‖z‖ ≤ 1024 * H * √h ∧
   η * |mixedHeat h z| < orientation b * g (w + z) * mixedHeat h z ∧
   η * |mixedHeat h z| <
    orientation b * (g (w+z) - g (w + turn b z)) * mixedHeat h z}

/-- Admissible center for testing the short velocity. -/
def Foot (x w : Point) (b : Bool) : Prop :=
  if b then x.2 ≤ x.1 ∧ w.1 = x.1 ∧ w.2 ∈ Icc (0:ℝ) x.2
  else x.1 ≤ x.2 ∧ w.2 = x.2 ∧ w.1 ∈ Icc (0:ℝ) x.1

/-- A positive-coordinate label above a logarithmic short-side threshold. -/
def Incoming (g : Field) (B : ℝ) (x : Point) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ g x ≠ 0 ∧
  (1 + log (B / |g x|)) ^ 2 < -log (min x.1 x.2)

/-- Positive-area sets of contributors in the previous generation. -/
def Stock (g : Field) (A G B : ℝ) (x : Point) (h : ℝ) : Prop :=
  ∃ (w : Point) (b : Bool), Foot x w b ∧
    let E := wing g w b (A * G / (((1024:ℕ):ℝ) * depth x)) (depth x) ‖x‖ h
    MeasurableSet E ∧ ENNReal.ofReal (h * G / (((64:ℕ):ℝ) * depth x)) ≤ volume E ∧
    ∀ z ∈ E, Incoming g B (|(w+z).1|,|(w+z).2|)

/-- A positive slice in the true velocity and its accompanying material. -/
def SourceAt (g : Field) (A G B : ℝ) (x : Point) (h : ℝ) : Prop :=
  Band x G h ∧ Stock g A G B x h ∧
  A * G / depth x + ((1024 : ℕ) : ℝ) * A * √h / ‖x‖ ≤
    -(h * ratio x (∫ z, g (x-z) • velocityHeat h z)) ∧
  ∃ p q, Pair g x (A * G / (((1024 : ℕ) : ℝ) * depth x)) h p q ∧
    ∃ z : Point, (z = p ∨ z = q) ∧ A * G / (((2048 : ℕ) : ℝ) * depth x) ≤ |g z| ∧
      |g (|z.1|, |z.2|)| = |g z| ∧ Incoming g B (|z.1|, |z.2|)

/-- Many separated contributions to one and the same pressure event. -/
def Multiple (g : Field) (A G B : ℝ) (x : Point) : Prop :=
  ∀ m : ℕ, (m:ℝ) ≤ G → ∃ S : Finset ℝ, S.card = m ∧ Separated S ∧ ∀ h ∈ S, SourceAt g A G B x h

/-- All first crossings for a single carrier force material in the preceding set. -/
def Link (θ : History) (u : ℝ → Point → Point) (T a A c B D : ℝ) : Prop :=
  ∀ t ∈ Ioo a T, ∀ x, Incoming (θ t) D x →
    ∃ X, Characteristic u t X ∧ X t = x ∧
      (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ t x) ∧
      ∀ r : ℝ, c * (1 + log (D / |θ t x|)) ^ 2 < r →
        r < c * (-log (min x.1 x.2)) →
        ∃ s ∈ Ioo a t, budgetValue 0 c T s (depth (X s)) = r ∧
          (∀ v ∈ Ico a s, budgetValue 0 c T v (depth (X v)) < r) ∧
          Multiple (θ s) A (c / (((8:ℕ):ℝ) * (T-s))) B (X s)

/-- A late tail common to every generation and involving just the given solution. -/
def Ancestry : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    OddOdd f → (∀ z, |f z| ≤ A) → (∀ S ∈ Ioo 0 T, Closed single f S θ u) →
    ∀ t₀ ∈ Ico 0 T, ∀ n : ℕ, ∃ a ∈ Ioo t₀ T,
      (∀ s ∈ Ioo a T, (n:ℝ) + 1 ≤ c / (((8:ℕ):ℝ) * (T-s))) ∧
      ∃ B : ℕ → ℝ, ∀ j, A ≤ B j ∧ B j + 1 ≤ B (j+1) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo a T, Represents (θ t) (u t) (B j) C ∧
          (C < |-(fderiv ℝ (u t) 0 (1,0)).1| → ∃ x, Incoming (θ t) (B j) x) ∧
          ∀ x : Point, 0 < x.1 → 0 < x.2 → deep (θ t) (B j) x ≠ 0 → Incoming (θ t) (B j) x) ∧
        Link θ u T a A c (B j) (B (j+1))

end Feed

end Plane
end LogEuler
