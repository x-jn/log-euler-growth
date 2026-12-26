/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Faces

/-! Area comparison for every scalar value test under the actual active evolution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {T a b L : ℝ} {u : Wind} {Φ : Flow} {f : Field} {θ : History}

private theorem positive (hf : Tracks u T Φ) (hL : 0 ≤ L) (hs : Separates u T L)
    (hz : ∀ r ∈ Icc 0 T, ∀ y, (u r (y,0)).2 = 0)
    (ha : 0 ≤ a) (hb : b ∈ Icc 0 T) {z : Point} (hy : 0 < z.2) :
    ∀ t ∈ Icc a b, 0 < (Φ b z t).2 := by
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ha.trans ht.1,ht.2.trans hb.2⟩
  obtain ⟨hx,he⟩ := hf.1 b hb z
  by_contra! hi
  have hy' : 0 < (Φ b z b).2 := he.symm ▸ hy
  obtain ⟨s,hs',h0⟩ := intermediate_value_Icc ht.2
    (hx.1.snd.mono (Icc_subset_Icc ht'.1 hb.2))
    (show (0:ℝ) ∈ Icc (Φ b z t).2 (Φ b z b).2 from ⟨hi,hy'.le⟩)
  have hr := Icc_subset_Icc ht'.1 hb.2 hs'
  have hv := hf.axis hr hL hs hz (Φ b z s).1 b hb
  rw [← h0, Prod.mk.eta,hf.2.1 b hb s hr b hb] at hv
  exact hy'.ne' (hv.trans h0)

theorem Outflow.measurable_interior {n : ℕ} {F : Fin n → ℝ × Point → ℝ}
    (hf : Outflow F u a b) {t : ℝ} (ht : t ∈ Icc a b) :
    MeasurableSet (interiorAt F t) := by
  have hc (i : Fin n) : Continuous (fun x => F i (t,x)) := by
    exact (hf.1 i).comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht,mem_univ _⟩)
  change MeasurableSet ({x : Point | 0 < x.2} ∩ {x : Point | ∀ i, 0 < F i (t,x)})
  apply MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (hc i).measurable

theorem retention : Retention single := by
  intro f θ u T a b h ho ha hab hb n F hF D hD
  have hat : a ∈ Icc 0 T := ⟨ha,hab.trans hb⟩
  have hbt : b ∈ Icc 0 T := ⟨ha.trans hab,hb⟩
  obtain ⟨K,hK,hs,Φ,hf,hv⟩ := Dipole.flow_of_single h
  have hax := fun r hr x => (h.axes unique_single ho (t := r) hr x).2
  have he := (hF.measurable_interior (t := b) ⟨hab,le_rfl⟩).inter
    (hD.preimage (h.rapid_at hbt).1.continuous.measurable)
  rw [← hv b hbt a hat _ he]
  apply measure_mono
  rintro _ ⟨z,⟨hz,hzd⟩,rfl⟩
  obtain ⟨hx,hz'⟩ := hf.1 b hbt z
  refine ⟨hF.backward ha hab hb hx (positive hf hK hs hax ha hbt hz.1) (hz'.symm ▸ hz),?_⟩
  change θ a (Φ b z a) ∈ D
  rw [h.conserved hx hat,← h.conserved hx hbt,hz']
  exact hzd

end LogEuler.Plane.Transfer
