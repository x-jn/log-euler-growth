/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Range
public import LogEuler.Tail.Kernel
public import LogEuler.Tail.Continuation

/-! The original Fourier law with a weighted first-derivative local theory. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace LogEuler.Plane

theorem HeatLaw.theory {m P : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hm : HeatLaw m μ)
    (hb : SymbolBound m) (he : MomentEstimate m P) : Local m ∧ Continues m := by
  obtain ⟨s,hs,hs',hi⟩ := he.tail hm
  obtain ⟨M,hM,hk⟩ := hm.tail_kernel hs hs'.le hi
  have hr : Represents (heatKernel μ) m := by
    intro f hf
    obtain ⟨u,hv,_⟩ := hf.moments.existsUnique_velocity_of_bound hb hf.integrable
    have hw : u = fun x => ∫ z, f (x-z) • heatKernel μ z := funext fun x =>
      (hv.heat_law hf hm x).2.trans (hm.tail_convolution hs hs'.le hi hf x)
    rw [← hw]
    exact hv
  exact ⟨Picard.Tail.local_of_kernel hk hM hr,
    Picard.Tail.continue_of_kernel hk hM hr (hm.lipEstimate he)⟩

variable {p : ℝ}

theorem logPower_local (hp : 0 < p) (hp1 : p ≤ 1) :
    Local (logPower p) ∧ Continues (logPower p) := by
  obtain ⟨μ,_,hm⟩ := logPower_law hp hp1
  exact hm.theory (SymbolBound.logPower_bound hp.le) (moment_logPower hp hp1)

theorem doublePower_local (hp : 0 < p) (hp1 : p ≤ 1) :
    Local (doublePower p) ∧ Continues (doublePower p) := by
  obtain ⟨μ,_,hm⟩ := doublePower_law hp hp1
  exact hm.theory (SymbolBound.doublePower_bound hp.le) (moment_doublePower hp hp1)

end LogEuler.Plane
