/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Theory
public import LogEuler.Rates

/-! Planar theory, with the exact low-frequency law in both ranges. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane

variable {p : ℝ}

/-- The constant depends on the exponent. -/
theorem logPower_estimate (hp : 0 < p) : LipEstimate (logPower p) (logScale p) := by
  obtain ⟨n,μ,_,hm⟩ := Higher.log_law hp
  exact hm.lipEstimate (Higher.log_moment hp)

theorem doublePower_estimate (hp : 0 < p) :
    LipEstimate (doublePower p) (Higher.doubleLevel p) := by
  obtain ⟨n,μ,_,hm⟩ := Higher.double_law hp
  exact hm.lipEstimate (Higher.double_moment hp)

theorem logPower_integrable_range (hp : 1/2 < p) :
    Local (logPower p) ∧ Lifespan (logPower p) := by
  have h : 0 < p := by linarith
  obtain ⟨n,μ,_,hm⟩ := Higher.log_law h
  exact hm.theory (SymbolBound.logPower_bound h.le)
    (logPower_moment_estimate (by norm_num) hp).1

theorem doublePower_integrable_range (hp : 1/2 < p) :
    Local (doublePower p) ∧ Lifespan (doublePower p) := by
  have h : 0 < p := by linarith
  obtain ⟨n,μ,_,hm⟩ := Higher.double_law h
  exact hm.theory (SymbolBound.doublePower_bound h.le) (Higher.double_half hp)

theorem Lifespan.continues {m : ℝ → ℝ} (hl : Lifespan m) (hu : Unique m) :
    Continues m := by
  intro f T θ u h hs B hb
  exact hl.continue_open hu h hs hb

theorem logPower_theory (hp : 0 < p) : Local (logPower p) ∧ Continues (logPower p) := by
  rcases le_or_gt p 1 with h | h
  · exact logPower_local hp h
  obtain ⟨hl,ht⟩ := logPower_integrable_range (by linarith : 1/2 < p)
  exact ⟨hl,ht.continues hl.1⟩

theorem doublePower_theory (hp : 0 < p) :
    Local (doublePower p) ∧ Continues (doublePower p) := by
  rcases le_or_gt p 1 with h | h
  · exact doublePower_local hp h
  obtain ⟨hl,ht⟩ := doublePower_integrable_range (by linarith : 1/2 < p)
  exact ⟨hl,ht.continues hl.1⟩

theorem logPower_time (hp : 0 < p) : TimeScale (logPower p) (fun x => x ^ (-p)) := by
  obtain ⟨hl,hc⟩ := logPower_theory hp
  exact (logPower_estimate hp).log_time hp hl hc

theorem doublePower_time (hp : 1 < p) :
    TimeScale (doublePower p) (fun x => (1+log x)^(1-p)) := by
  obtain ⟨hl,hc⟩ := doublePower_theory (zero_lt_one.trans hp)
  exact (doublePower_estimate (zero_lt_one.trans hp)).double_time hp hl hc

end LogEuler.Plane
