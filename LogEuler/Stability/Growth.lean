/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module

public import LogEuler.Stability.Speed
public import LogEuler.Stability.Small
public import LogEuler.Stability.Slab
public import LogEuler.Stability.Compare
public import LogEuler.Stability.Full
public import LogEuler.Stability.Scale
public import LogEuler.Euler.Global

/-! Whole-slab growth and its alternative for the unperturbed family. -/
@[expose] public section
noncomputable section
open Real Set Filter
namespace LogEuler.Plane

variable {p : ℝ}

theorem logPower_comparison (hp : 0 < p) : UniformComparison (logPower p) :=
  uniformComparison_of_speed (SymbolBound.logPower_bound hp.le) (log_compact_speed hp)
    (log_speed hp)

theorem doublePower_comparison (hp : 0 < p) : UniformComparison (doublePower p) :=
  uniformComparison_of_speed (SymbolBound.doublePower_bound hp.le) (double_compact_speed hp)
    (double_speed hp)

theorem logPower_stable (hp : 0 < p) : StableSlab (logPower p) :=
  UniformComparison.stable (logPower_comparison hp) (log_lip_small hp) (logPower_estimate hp)
    (logPower_theory hp).1 (logPower_theory hp).2

theorem doublePower_stable (hp : 0 < p) : StableSlab (doublePower p) :=
  UniformComparison.stable (doublePower_comparison hp) (double_lip_small hp) (doublePower_estimate hp)
    (doublePower_theory hp).1 (doublePower_theory hp).2

theorem logPower_persistence (hp : 0 < p) : BlockPersistence (logPower p) :=
  (logPower_rate hp).persistence (SymbolBound.logPower_bound hp.le)
    (Higher.log_slow hp) (logPower_theory hp).1 (logPower_stable hp)
    (logPower_estimate hp) (log_uniform_strain hp) (log_speed hp)

theorem logPower_alternative (hp : 0 < p) :
    Sustains (logPower p) (logScale p) ∨ Fine.CoarseBreakdown (logPower p) :=
  (logPower_persistence hp).log_sustains_or_coarse_breakdown hp

theorem doublePower_persistence (hp : 0 < p) : BlockPersistence (doublePower p) :=
  (doublePower_rate hp).persistence (SymbolBound.doublePower_bound hp.le)
    (Higher.double_slow hp) (doublePower_theory hp).1 (doublePower_stable hp)
    (doublePower_estimate hp) (double_uniform_strain hp) (double_speed hp)

theorem doublePower_alternative (hp : 0 < p) :
    Sustains (doublePower p) (Higher.doubleLevel p) ∨ Fine.CoarseBreakdown (doublePower p) :=
  (doublePower_persistence hp).double_sustains_or_coarse_breakdown hp

/-- One smooth solution realizes the lower bound at every time. -/
theorem doublePower_sustains (hp : 0 < p) (hp' : p ≤ 1) :
    Sustains (doublePower p) (Higher.doubleLevel p) :=
  (doublePower_persistence hp).double_sustains (doublePower_regular hp.le hp').2 hp

end LogEuler.Plane
