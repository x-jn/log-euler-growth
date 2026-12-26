/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Axis
public import LogEuler.StrainWindow

/-! A necessary cost of resupplying the quadrants from one smooth scalar. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

/-- Positive coordinates. The weight diverges at the axes and at infinity. -/
def depth (x : Point) : ℝ :=
  1 + (((2:ℕ):ℝ) * log (1 + x.1) - log x.1) + (((2:ℕ):ℝ) * log (1 + x.2) - log x.2)

/-- Relative increments along the longer coordinate, with overlap of the cones. -/
def Tangent (g : Field) (K : ℝ) : Prop :=
  (∀ x y h : ℝ, |y| ≤ ((2:ℕ):ℝ) * |x| → |x| * |g (x+h,y) - g (x,y)| ≤ K * |h|) ∧
  (∀ x y h : ℝ, |x| ≤ ((2:ℕ):ℝ) * |y| → |y| * |g (x,y+h) - g (x,y)| ≤ K * |h|)

/-- Relative coordinate increments, including the thinner direction. -/
def Relative (g : Field) (K : ℝ) : Prop :=
  (∀ x y h : ℝ, |x| * |g (x+h,y) - g (x,y)| ≤ K * |h|) ∧
  (∀ x y h : ℝ, |y| * |g (x,y+h) - g (x,y)| ≤ K * |h|)

/-- Decay of scalar values toward both reflection axes. -/
def Depleted (g : Field) (B b : ℝ) : Prop :=
  ∀ x : Point, 0 < x.1 → 0 < x.2 → |g x| ≤ B * exp (-b * depth x)

/-- A continuous majorant with uniformly bounded integrals on the open lifespan. -/
def Budget (T : ℝ) (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Ico 0 T) ∧ (∀ t ∈ Ico 0 T, 1 ≤ G t) ∧
  ∃ D : ℝ, ∀ S ∈ Ioo 0 T, (∫ t in (0:ℝ)..S, G t) ≤ D

/-- Finite integrated logarithmic cost in the long direction propagates a
positive power of decay. No sign in the open quadrant is required. -/
def NoFeed (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    0 < T → OddOdd f → (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ G, Budget T G → (∀ t ∈ Ico 0 T, Tangent (θ t) (exp (G t))) →
    ∃ B b : ℝ, 1 ≤ B ∧ 0 < b ∧ ∀ t ∈ Ico 0 T, Depleted (θ t) B b

/-- With both relative increments controlled, the smooth solution extends. -/
def Continue (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    0 < T → OddOdd f → (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ G, Budget T G → (∀ t ∈ Ico 0 T, Relative (θ t) (exp (G t))) →
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r

end LogEuler.Plane.Feed
