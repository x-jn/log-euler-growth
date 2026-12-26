/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Laplace.Seed
public import LogEuler.Laplace.Subordination
public import LogEuler.Laplace.Primitive
public import LogEuler.Laplace.Velocity
public import LogEuler.Laplace.Convolution
public import LogEuler.Local.Kernel

/-! Exact positive heat representations and the integrable-kernel range. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace LogEuler.Plane

theorem logPower_law {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ μ : Measure ℝ, SFinite μ ∧ HeatLaw (logPower p) μ := by
  obtain ⟨σ,_,hs,hf⟩ := power_seed hp hp1
  obtain ⟨ρ,_,hr,hg⟩ := hf.subordinate hs
  obtain ⟨hc,h0,hd⟩ := logPower_primitive hp
  exact hg.primitive hr hc h0 hd

theorem doublePower_law {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ μ : Measure ℝ, SFinite μ ∧ HeatLaw (doublePower p) μ := by
  obtain ⟨σ,_,hs,hf⟩ := power_seed hp hp1
  obtain ⟨ρ,_,hr,hg⟩ := hf.subordinate hs
  obtain ⟨ν,_,hv,hh⟩ := hg.subordinate (hr.mono fun _ h => h.le)
  obtain ⟨hc,h0,hd⟩ := doublePower_primitive hp
  exact hh.primitive hv hc h0 hd

variable {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ]

theorem HeatLaw.represents (hm : HeatLaw m μ) (hb : SymbolBound m)
    (hi : Integrable (fun h => 2 / √h) μ) : Represents (heatKernel μ) m := by
  intro f hf
  obtain ⟨u,hv,_⟩ := hf.moments.existsUnique_velocity_of_bound hb hf.integrable
  have he : u = fun x => ∫ z, f (x-z) • heatKernel μ z := funext fun x =>
    (hv.heat_law hf hm x).2.trans (hm.convolution hi hf x)
  rw [← he]
  exact hv

theorem HeatLaw.lifespan (hm : HeatLaw m μ) (hb : SymbolBound m)
    (hi : Integrable (fun h => 2 / √h) μ) : Local m ∧ Lifespan m :=
  let hk := hm.represents hb hi
  let h := (hm.kernel_l1 hi).1
  ⟨hk.localTheory h, hk.lifespan h⟩

end LogEuler.Plane
