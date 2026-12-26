/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Edge

/-! Simultaneous entry into a vacant strip with new horizontal gradients. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle

/-- One smooth solution on a full time interval for each prescribed block length.
Every square in the block starts in a vacant vertical strip. On the latter half
of the interval each square is filled and has a short transition to its left. -/
def Filling (m : ℝ → ℝ) : Prop :=
  ∃ K D : ℕ, 1 ≤ K ∧ K < D ∧ ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ r : ℕ, 0 < r →
      ∃ (f : Field) (θ : History) (u : Wind) (T : ℝ), T * r = c ∧
        Edge f ((1/((2:ℕ):ℝ):ℝ)^(K*r)) ((1/((2:ℕ):ℝ):ℝ)^(D*r)) ∧
        ((2:ℕ):ℝ)^(D*r) ≤ slope f ∧ slope f ≤ C * ((2:ℕ):ℝ)^(D*r) ∧ Closed m f T θ u ∧
        ∀ t ∈ Icc (T/((2:ℕ):ℝ)) T,
          (∀ j < r, Active (θ t) (K*r+j) ((1/((2:ℕ):ℝ):ℝ)^(D*r+r))) ∧
          ((2:ℕ):ℝ)^(D*r+r) ≤ slope (θ t) ∧
          let g := selection (θ t) 1 (K*r) r
          Split (θ t) g (u t) ∧
          gain * (r:ℝ)^2 ≤ (∫ p in mixDomain, mixtureValue g p) ∧
          (∫ p in mixDomain, mixtureValue g p) ≤ -(fderiv ℝ (u t) 0 (1,0)).1

end LogEuler.Plane.Transfer
