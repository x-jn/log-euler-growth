/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Laws
public import LogEuler.Laplace.Estimate

/-! Estimates and the range in which global integrability of the kernel suffices. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

variable {p : ℝ}

theorem logPower_lip (hp : 0 < p) (hp1 : p ≤ 1) :
    LipEstimate (logPower p) (logScale p) := by
  obtain ⟨μ,_,hm⟩ := logPower_law hp hp1
  exact hm.lipEstimate (moment_logPower hp hp1)

theorem doublePower_lip (hp : 0 < p) (hp1 : p ≤ 1) :
    LipEstimate (doublePower p) doubleScale := by
  obtain ⟨μ,_,hm⟩ := doublePower_law hp hp1
  exact hm.lipEstimate (moment_doublePower hp hp1)

theorem MomentEstimate.tail {m P : ℝ → ℝ} (he : MomentEstimate m P)
    {μ : Measure ℝ} [SFinite μ] (hm : HeatLaw m μ) :
    ∃ s : ℝ, 1/2 ≤ s ∧ s < 1 ∧ Integrable (fun h : ℝ => h^(-s)) μ := by
  obtain ⟨_,_,ha⟩ := he
  obtain ⟨s,hs,h1,_,hi,_⟩ := ha 1 le_rfl
  exact ⟨1-s,by linarith,by linarith,(hm.mellin (by linarith : 0 < 1-s) hi).1⟩

private theorem half_mass {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hm : HeatLaw m μ)
    (hb : SymbolBound m)
    (hi : IntegrableOn (fun q : ℝ => q^((1-1/2:ℝ)-1) * (m (√q) / q)) (Ioi 0)) :
    Local m ∧ Lifespan m := by
  rw [show (1-1/2:ℝ) = 1/2 by norm_num] at hi
  exact hm.lifespan hb (hm.mass hi)

theorem logPower_l1Theory (hp : 1/2 < p) (hp1 : p ≤ 1) :
    Local (logPower p) ∧ Lifespan (logPower p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨μ,_,hm⟩ := logPower_law hp0 hp1
  obtain ⟨_,_,h⟩ := logPower_moment hp0 hp1
  exact half_mass hm (SymbolBound.logPower_bound hp0.le) (h (1/2) (by norm_num) le_rfl hp).1

theorem doublePower_l1Theory (hp : 1/2 < p) (hp1 : p ≤ 1) :
    Local (doublePower p) ∧ Lifespan (doublePower p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨μ,_,hm⟩ := doublePower_law hp0 hp1
  obtain ⟨_,_,h⟩ := doublePower_moment hp0 hp1
  exact half_mass hm (SymbolBound.doublePower_bound hp0.le) (h (1/2) (by norm_num) le_rfl hp).1

end LogEuler.Plane
