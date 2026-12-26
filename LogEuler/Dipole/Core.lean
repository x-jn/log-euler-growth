/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Saddle.Core
public import LogEuler.Steady.Gradient
public import LogEuler.Steady.Cutoff

/-! A positive lobe of a planar vortex pair at unit mass and impulse. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Dipole

open Steady

def mirror (x : Point) : Point := (x.1, -x.2)
def refl (f : Field) : Field := fun z => f (mirror z)
def shift (a : Point) (f : Field) : Field := fun z => f (z - a)
def pair (f : Field) : Field := fun z => f z - refl f z
def upper (f : Field) : Field := fun z => max (f z) 0
def mass (f : Field) : ℝ := ∫ z, f z
def impulse (f : Field) : ℝ := ∫ z, z.2 * f z
def S (f g : Field) : ℝ := ∫ z, f z * stream g z
def R (f g : Field) : ℝ := S f (refl g)
def energy (f : Field) : ℝ := S f f - R f f

structure Test (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  cpt : HasCompactSupport f

structure Cap (A : ℝ) (f : Field) : Prop extends Test f where
  nn : ∀ z, 0 ≤ f z
  le : ∀ z, f z ≤ A

structure Pool (A : ℝ) (f : Field) : Prop extends Cap A f where
  above : ∃ r : ℝ, 0 < r ∧ ∀ z : Point, z.2 ≤ r → f z = 0
  unit : mass f = 1
  mom : impulse f = 1

structure Near (A h : ℝ) (f : Field) : Prop extends Pool A f where
  top : ∀ g, Pool A g → energy g ≤ energy f + h

def Within (f : Field) (z : Point) (r : ℝ) : Prop :=
  ∀ x, f x ≠ 0 → ‖x-z‖ ≤ r

structure Cluster (A r m : ℝ) (f : Field) (x : ℝ) : Prop where
  pool : Pool A f
  split : ∃ p e : Field, Cap A p ∧ Cap A e ∧ f = p + e ∧
    Within p (x,1) r ∧ mass e ≤ m

def center (x : ℝ) : Point := (x, 1)
def speed : ℝ := -2 * singleRadial 4
def offset : ℝ := √3
def model (z : Point) : Point :=
  singleKernel (z - (0,1)) - singleKernel (z - (0,-1))

def weight (p : Point) : ℝ := exp (-p.2) / (4 * π * (p.1*p.2))
def large (τ : ℝ) : Set Point := {p ∈ mixDomain | τ ≤ p.1 * p.2}
def peak (τ : ℝ) : ℝ := ∫ p in large τ, weight p
def ceilingAt (τ : ℝ) : ℝ := 100000000 / τ
def tiny (τ : ℝ) : ℝ := √τ / 100

end LogEuler.Plane.Dipole

