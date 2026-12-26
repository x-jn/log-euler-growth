/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Window
public import LogEuler.Gradient

/-! A moving hyperbolic region measured in physical coordinates. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Saddle

abbrev Wind := ℝ → Point → Point
abbrev Flow := ℝ → Point → ℝ → Point

/-- The actual trajectories started at arbitrary times, with their quantitative
continuous dependence on the initial position. -/
def Tracks (u : Wind) (T : ℝ) (Φ : Flow) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x, Characteristic u T (Φ t x) ∧ Φ t x t = x) ∧
  (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ x, Φ s (Φ t x s) r = Φ t x r) ∧
  ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y,
    ‖Φ t x s - Φ t y s‖ ≤ L * ‖x-y‖

def Separates (u : Wind) (T L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖

def Area (Φ : Flow) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ E : Set Point, MeasurableSet E →
    volume ((fun x => Φ t x s) '' E) = volume E

def wedge (x y : Point) : ℝ := x.1 * y.2 - x.2 * y.1

def Tri (Φ : Flow) (t : ℝ) (x : Point) (h s : ℝ) : ℝ :=
  wedge (Φ t (x+(h,0)) s - Φ t x s) (Φ t (x+(0,h)) s - Φ t x s)

/-- Two horizontal bands of outflow, vertical inflow toward the moving center,
and a material horizontal axis. The velocity law is given separately. -/
def Chamber (u : Wind) (T : ℝ) (X : ℝ → ℝ) (d c : ℝ) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ X t) ∧
  (∀ t ∈ Icc 0 T, ∀ x, (u t (x,0)).2 = 0) ∧
  ∀ t ∈ Ioo 0 T, ∀ z : Point,
    |z.1-X t| ≤ 2*d → |z.2| ≤ d →
      (d ≤ z.1-X t → c ≤ (u t z).1 - deriv X t) ∧
      (z.1-X t ≤ -d → (u t z).1 - deriv X t ≤ -c) ∧
      (d/2 ≤ z.2 → (u t z).2 ≤ -c) ∧ (z.2 ≤ -(d/2) → c ≤ (u t z).2)

def Marked (f : Field) (x d a : ℝ) : Prop :=
  (∀ y, f (y,0) = 0) ∧
  ∀ z : Point, |z.1-x| ≤ 2*d → |z.2| = d → a ≤ |f z|

def cell (x d : ℝ) : Set Point := {z | |z.1-x| ≤ 2*d ∧ |z.2| ≤ d}

def Remains (Φ : Flow) (X : ℝ → ℝ) (d t : ℝ) (z : Point) : Prop :=
  ∀ s ∈ Icc 0 t, Φ t z s ∈ cell (X s) d

def widthAt (θ : History) (a t : ℝ) : ℝ := a / (2 * (1 + slope (θ t)))

def bandAt (X : ℝ → ℝ) (θ : History) (d a t : ℝ) : Set Point :=
  Icc (X t + 5*d/4) (X t + 7*d/4) ×ˢ Icc 0 (widthAt θ a t)

def Spaced (T g : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop :=
  (∀ i < n, τ i ∈ Icc 0 T) ∧ ∀ i j : ℕ, i < j → j < n → τ i + g ≤ τ j

def RecordBound (θ : History) (T g C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ τ : ℕ → ℝ, Spaced T g n τ →
    ∑ i ∈ Finset.range n, (1 + slope (θ (τ i)))⁻¹ ≤ C

/-- A fixed, smooth, unforced planar datum. The same constants work through
every closed smooth interval in its lifespan. -/
def OneDatum (m : ℝ → ℝ) : Prop :=
  ∃ f : Field, Rapid f ∧ HasCompactSupport f ∧ (∀ x y : ℝ, f (x,-y) = -f (x,y)) ∧
    (∀ z : Point, 0 ≤ z.2 → 0 ≤ f z) ∧ (∃ z, 0 < f z) ∧
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧ ∀ {T : ℝ} {θ : History} {u : Wind},
      Closed m f T θ u → RecordBound θ T g C

end LogEuler.Plane.Saddle
