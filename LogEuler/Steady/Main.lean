/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Compare
public import LogEuler.Steady.Equilibrium
public import LogEuler.Steady.Persistence

/-! Unconditional growth of actual planar solutions on any finite observation interval. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

theorem shadow : Shadow := shadow_of_comparison comparison

theorem full_slabs : FullSlabs :=
  full_of_sequence (sequence_of_reference reference shadow)

theorem arbitrary_slabs : ArbitrarySlabs := arbitrary_of_full full_slabs

end LogEuler.Plane.Steady
