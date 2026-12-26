/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Challenge.Sources

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler
namespace Plane
/-- The positive constant from the signed mixed heat kernel. -/
def gain : ℝ := exp (-1) * (exp (-2) / (1024 * π))

end Plane
end LogEuler
