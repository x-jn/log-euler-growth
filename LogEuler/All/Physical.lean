/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Compression
public import LogEuler.All.CrossIntegrable
public import LogEuler.Higher.Theory

/-! Physical representation of the mixed entry at a zero of the scalar. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace LogEuler.Plane.Higher

variable {m P : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} [SFinite μ]

/-- The untruncated mixed kernel acts by an absolutely convergent integral
at the origin when the scalar vanishes there. -/
theorem Law.cross_physical (h : Law n m μ) (hm : SymbolBound m)
    (he : MomentEstimate m P) {f : Field} {u : Point → Point}
    (hv : Velocity m f u) (hf : Rapid f) (hz : f 0 = 0) :
    Integrable (fun z => f z * crossKernel n μ z) ∧
      -(fderiv ℝ u 0 (1,0)).1 = ∫ z, f z * crossKernel n μ z := by
  obtain ⟨C,_,hc⟩ := he
  obtain ⟨s,hs,hs',-,hi,hb⟩ := hc 1 le_rfl
  have hj := cross_integrable (n := n) h.1 hs hs' (h.mellin_bound hs hs' hi hb).1 hf hz
  have hk : (fun z => ∫ t, f z * crossHeat n t z ∂μ) = fun z => f z * crossKernel n μ z :=
    funext fun _ => integral_const_mul _ _
  refine ⟨hj.integral_prod_right.congr (Eventually.of_forall (congr_fun hk)), ?_⟩
  rw [(h.cross_strain hm hf hv).2, integral_integral_swap hj]
  exact congrArg (fun F : Field => ∫ z, F z) hk

end LogEuler.Plane.Higher
