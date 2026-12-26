/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Cells
public import LogEuler.All.KernelSign
public import LogEuler.All.Physical
public import LogEuler.All.Scale
public import LogEuler.All.Speed
public import LogEuler.All.Records
public import LogEuler.Powers

/-! Whole-plane gradient records at every strictly positive exponent. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace LogEuler.Plane.Higher

/-- A signed near field and a bounded remainder are sufficient at a stagnation point. -/
theorem Law.compression_block {m P : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} [SFinite μ]
    (h : Law n m μ) (hm : SymbolBound m) (hs : Slowly m) (he : MomentEstimate m P) :
    BlockRate m := by
  obtain ⟨Q,hQ,hn⟩ := h.crossKernel_near hs
  obtain ⟨B,hB,hf⟩ := h.crossKernel_far hs hQ
  refine blockRate_of_kernel hs hQ hB hf hn ?_
  intro f u hv hr ho
  exact h.cross_physical hm he hv hr (ho.vanish (by simp))

end LogEuler.Plane.Higher

namespace LogEuler.Plane

variable {p : ℝ}

/-- Small-scale parameters are chosen after fixing the exponent. -/
theorem logPower_rate (hp : 0 < p) : BlockRate (logPower p) := by
  obtain ⟨n,μ,_,h⟩ := Higher.log_law hp
  exact h.compression_block (SymbolBound.logPower_bound hp.le) (Higher.log_slow hp)
    (Higher.log_moment hp)

theorem doublePower_rate (hp : 0 < p) : BlockRate (doublePower p) := by
  obtain ⟨n,μ,_,h⟩ := Higher.double_law hp
  exact h.compression_block (SymbolBound.doublePower_bound hp.le) (Higher.double_slow hp)
    (Higher.double_moment hp)

theorem logPower_growth (hp : 0 < p) : BlockGrowth (logPower p) := by
  obtain ⟨hl,hc⟩ := logPower_theory hp
  exact (logPower_rate hp).growth (SymbolBound.logPower_bound hp.le) (Higher.log_slow hp)
    hl hc (logPower_estimate hp) (log_uniform_strain hp) (log_speed hp)

theorem doublePower_growth (hp : 0 < p) : BlockGrowth (doublePower p) := by
  obtain ⟨hl,hc⟩ := doublePower_theory hp
  exact (doublePower_rate hp).growth (SymbolBound.doublePower_bound hp.le) (Higher.double_slow hp)
    hl hc (doublePower_estimate hp) (double_uniform_strain hp) (double_speed hp)

theorem logPower_amplifies (hp : 0 < p) : Amplifies (logPower p) (logScale p) :=
  (logPower_growth hp).log_amplifies hp

theorem doublePower_amplifies (hp : 0 < p) :
    Amplifies (doublePower p) (Higher.doubleLevel p) :=
  (doublePower_growth hp).double_amplifies hp

end LogEuler.Plane
