/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Challenge.Gain

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler
namespace Plane

namespace Transfer
open Saddle

/-- Open positive sides above the horizontal axis. -/
def interiorAt {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (t : ℝ) : Set Point :=
  {x | 0 < x.2 ∧ ∀ i, 0 < F i (t,x)}

/-- Moving sides allowing equality, still above the axis. -/
def regionAt {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (t : ℝ) : Set Point :=
  {x | 0 < x.2 ∧ ∀ i, 0 ≤ F i (t,x)}

/-- Strict outward velocity on each moving side, only where all other inequalities hold. -/
def Outflow {n : ℕ} (F : Fin n → ℝ × Point → ℝ) (u : Wind) (a b : ℝ) : Prop :=
  (∀ i, ContinuousOn (F i) (Icc a b ×ˢ univ)) ∧
  ∀ t ∈ Ioo a b, ∀ x ∈ regionAt F t, ∀ i, F i (t,x) = 0 →
    ∃ L : (ℝ × Point) →L[ℝ] ℝ, HasFDerivAt (F i) L (t,x) ∧ L (1,u t x) < 0

/-- Comparison of the areas with prescribed scalar values. -/
def Retention (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {θ : History} {u : Wind} {T a b : ℝ},
    Closed m f T θ u → OddOdd f → 0 ≤ a → a ≤ b → b ≤ T →
    ∀ {n : ℕ} (F : Fin n → ℝ × Point → ℝ), Outflow F u a b →
    ∀ D : Set ℝ, MeasurableSet D →
      volume (interiorAt F b ∩ θ b ⁻¹' D) ≤ volume (regionAt F a ∩ θ a ⁻¹' D)

/-- The true scalar above threshold in a consecutive block of squares. -/
def selection (g : Field) (v : ℝ) (k r : ℕ) : Field :=
  ((⋃ j ∈ Finset.range r, square (k+j)) ∩ g ⁻¹' Ici v).indicator g

/-- The measured Fourier strain splits into integrable contributions from the indicated material and its complement. -/
def Split (g h : Field) (w : Point → Point) : Prop :=
  (∀ s : ℝ, 0 < s → Integrable (fun z => h z * mixedHeat s z) ∧
    Integrable (fun z => (g z - h z) * mixedHeat s z)) ∧
  IntegrableOn (mixtureValue h) mixDomain ∧
  IntegrableOn (mixtureValue (g-h)) mixDomain ∧
  -(fderiv ℝ w 0 (1,0)).1 =
    (∫ p in mixDomain, mixtureValue h p) + ∫ p in mixDomain, mixtureValue (g-h) p

/-- Material supplied from an initial region with small deficiency produces measured strain. -/
def Delivery (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {θ : History} {u : Wind} {T a b v : ℝ},
    Closed m f T θ u → OddOdd f → 0 ≤ a → a ≤ b → b ≤ T → 0 < v →
    ∀ {n : ℕ} (F : Fin n → ℝ × Point → ℝ), Outflow F u a b →
    ∀ k r : ℕ, 0 < r →
      (∀ j < r, square (k+j) ⊆ interiorAt F b) →
      volume (regionAt F a ∩ θ a ⁻¹' Iio v) ≤
        ENNReal.ofReal (width (k+(r-1)) ^ 2 / 2) →
      let g := selection (θ b) v k r
      Split (θ b) g (u b) ∧ (∀ j < r, v / 2 ≤ content g (k+j)) ∧
        gain * (v / 2) * ((k:ℝ)+1) * r ≤ ∫ p in mixDomain, mixtureValue g p

end Transfer
end Plane
end LogEuler
