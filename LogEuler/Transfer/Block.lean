/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Core
public import LogEuler.Feed.ChargeSum
public import LogEuler.Feed.Charge

/-! The contribution of material from specified simultaneous dyadic squares. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle

/-- The part of a scalar at or above threshold on one block of squares. -/
def selection (g : Field) (v : ℝ) (k r : ℕ) : Field :=
  ((⋃ j ∈ Finset.range r, square (k+j)) ∩ g ⁻¹' Ici v).indicator g

/-- A signed decomposition of the measured strain into two absolutely
integrable contributions from actual scalar values. -/
def Split (g h : Field) (w : Point → Point) : Prop :=
  (∀ s : ℝ, 0 < s → Integrable (fun z => h z * mixedHeat s z) ∧
    Integrable (fun z => (g z - h z) * mixedHeat s z)) ∧
  IntegrableOn (mixtureValue h) mixDomain ∧
  IntegrableOn (mixtureValue (g-h)) mixDomain ∧
  -(fderiv ℝ w 0 (1,0)).1 =
    (∫ p in mixDomain, mixtureValue h p) + ∫ p in mixDomain, mixtureValue (g-h) p

/-- An initial shortage smaller than half the smallest terminal square
yields pressure from the very same material, also when the rest has either sign. -/
def Delivery (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {θ : History} {u : Wind} {T a b v : ℝ},
    Closed m f T θ u → OddOdd f → 0 ≤ a → a ≤ b → b ≤ T → 0 < v →
    ∀ {n : ℕ} (F : Fin n → ℝ × Point → ℝ), Outflow F u a b →
    ∀ k r : ℕ, 0 < r →
      (∀ j < r, square (k+j) ⊆ interiorAt F b) →
      volume (regionAt F a ∩ θ a ⁻¹' Iio v) ≤
        ENNReal.ofReal (width (k+(r-1)) ^ 2 / ((2:ℕ):ℝ)) →
      let g := selection (θ b) v k r
      Split (θ b) g (u b) ∧ (∀ j < r, v / ((2:ℕ):ℝ) ≤ content g (k+j)) ∧
        gain * (v / ((2:ℕ):ℝ)) * ((k:ℝ)+1) * r ≤ ∫ p in mixDomain, mixtureValue g p

end LogEuler.Plane.Transfer
