/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Problem
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Backward flow on a rescaled time slab, for an integrable velocity kernel. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Picard

abbrev Space := ℝ × Point
abbrev Kernel := Point → Point
abbrev Map := ℝ → Space → Point

def unit : Set ℝ := Icc 0 1

def tube : Set Space := Ioo (-1:ℝ) 1 ×ˢ univ

theorem tube_open : IsOpen tube := isOpen_Ioo.prod isOpen_univ

theorem tube_convex : Convex ℝ tube := (convex_Ioo _ _).prod convex_univ

theorem zero_mem : (0:ℝ) ∈ unit := ⟨le_rfl, zero_le_one⟩

theorem one_mem : (1:ℝ) ∈ unit := ⟨zero_le_one, le_rfl⟩

theorem tube_mul {a : ℝ} (ha : a ∈ unit) {p : Space} (hp : p ∈ tube) (y : Point) :
    (a * p.1, y) ∈ tube := by
  have hh : |p.1| < 1 := abs_lt.mpr hp.1
  have hk : |a*p.1| < 1 := by
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt hh
  exact ⟨abs_lt.mp hk, mem_univ _⟩

def inner (P : Map) (a : ℝ) (z : Point) (p : Space) : Space :=
  (a * p.1, P a p - z)

def density (f : Field) (P : Map) (a : ℝ) (z : Point) (p : Space) : ℝ :=
  f (P 0 (inner P a z p))

def average (K : Kernel) (f : Field) (P : Map) (r : ℝ) (p : Space) : Point :=
  ∫ a in Icc r 1, ∫ z, density f P a z p • K z

def step (K : Kernel) (f : Field) (τ : ℝ) (P : Map) : Map :=
  fun r p => p.2 - (τ * p.1) • average K f P r p

def iter (K : Kernel) (f : Field) (τ : ℝ) : ℕ → Map
  | 0 => fun _ p => p.2
  | n+1 => step K f τ (iter K f τ n)

def size (K : Kernel) : ℝ := ∫ z, ‖K z‖

def Cts (P : Map) : Prop := ContinuousOn (Function.uncurry P) (unit ×ˢ tube)

def Smooth (P : Map) : Prop :=
  Cts P ∧ (∀ r ∈ unit, ContDiffOn ℝ ∞ (P r) tube) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ unit, ∀ p ∈ tube, ‖iteratedFDeriv ℝ k (P r) p‖ ≤ C

def Control (P : Map) : Prop :=
  ∀ r ∈ unit, ∀ p ∈ tube, ∀ q ∈ tube, ‖P r p - P r q‖ ≤ 2 * ‖p - q‖

def Ready (K : Kernel) (f : Field) (τ M : ℝ) : Prop :=
  Integrable K ∧ Rapid f ∧ 0 < τ ∧ 1 ≤ M ∧ size K ≤ M ∧
    (∀ x, |f x| ≤ M) ∧ (∀ x y, |f x - f y| ≤ M * ‖x-y‖) ∧ τ * M^2 ≤ 1/16

def Fixed (K : Kernel) (f : Field) (τ : ℝ) (P : Map) : Prop :=
  ∀ r ∈ unit, ∀ p ∈ tube, P r p = step K f τ P r p

def pull (P : Map) (f : Field) (τ : ℝ) : History :=
  fun t x => f (P 0 (t / τ, x))

def conv (K : Kernel) (θ : History) (t : ℝ) (x : Point) : Point :=
  ∫ z, θ t (x - z) • K z

end LogEuler.Plane.Picard
