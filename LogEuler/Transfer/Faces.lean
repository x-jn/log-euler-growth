/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Core
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Last contact with any moving side, including at corners. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

open Saddle
variable {n : ℕ} {a b T : ℝ} {u : Wind} {F : Fin n → ℝ × Point → ℝ}

private theorem last_contact (g : Fin n → ℝ → ℝ) (hab : a ≤ b)
    (hc : ∀ i, ContinuousOn (g i) (Icc a b))
    (hb : ∀ i, 0 < g i b)
    (hd : ∀ t ∈ Ioo a b, (∀ j, 0 ≤ g j t) →
      ∀ i, g i t = 0 → ∃ d : ℝ, HasDerivAt (g i) d t ∧ d < 0) :
    ∀ i, 0 ≤ g i a := by
  intro i
  by_contra! hi
  let E := ⋃ j, Icc a b ∩ (g j) ⁻¹' Iic 0
  have he : IsClosed E :=
    isClosed_iUnion_of_finite fun j =>
      (hc j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hE : IsCompact E := isCompact_Icc.of_isClosed_subset he
    (iUnion_subset fun _ => inter_subset_left)
  obtain ⟨t,ht,hl⟩ := hE.exists_isGreatest ⟨a,mem_iUnion.mpr
    ⟨i,⟨le_rfl,hab⟩,hi.le⟩⟩
  obtain ⟨j,⟨hat,htb⟩,hj⟩ := mem_iUnion.mp ht
  change g j t ≤ 0 at hj
  have htb' := htb.lt_of_ne (fun h => (hb j).not_ge (h ▸ hj))
  have hr (s : ℝ) (hs : s ∈ Ioc t b) (k : Fin n) : 0 < g k s := by
    by_contra! hk
    exact hs.1.not_ge (hl (mem_iUnion.mpr ⟨k,⟨hat.trans hs.1.le,hs.2⟩,hk⟩))
  have hge (k : Fin n) : 0 ≤ g k t := by
    by_contra! h
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc htb
      ((hc k).mono (Icc_subset_Icc_left hat))
      (show (0:ℝ) ∈ Icc (g k t) (g k b) from ⟨h.le,(hb k).le⟩)
    have hts := hs.1.lt_of_ne fun e => h.ne ((congrArg (g k) e).trans hs')
    exact (hr s ⟨hts,hs.2⟩ k).ne' hs'
  have hat' := hat.lt_of_ne fun h => hi.not_ge (h.symm ▸ hge i)
  obtain ⟨d,hd',hdn⟩ := hd t ⟨hat',htb'⟩ hge j (le_antisymm hj (hge j))
  apply hdn.not_ge
  apply ge_of_tendsto hd'.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr htb')] with q hq
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hq.1.le) (sub_nonneg.mpr
    (hj.trans (hr _ ⟨lt_add_of_pos_right t hq.1,by linarith [hq.2]⟩ j).le))

theorem Outflow.backward (hf : Outflow F u a b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {X : ℝ → Point} (hx : Characteristic u T X)
    (hy : ∀ t ∈ Icc a b, 0 < (X t).2)
    (he : X b ∈ interiorAt F b) : X a ∈ regionAt F a := by
  refine ⟨hy a ⟨le_rfl,hab⟩,last_contact (fun i t => F i (t,X t)) hab ?_ he.2 ?_⟩
  · intro i
    exact (hf.1 i).comp (continuousOn_id.prodMk (hx.1.mono (Icc_subset_Icc ha hb)))
      (fun s hs => ⟨hs,mem_univ _⟩)
  · intro t ht hm i hi
    obtain ⟨L,hl,hneg⟩ := hf.2 t ht _ ⟨hy t (Ioo_subset_Icc_self ht),hm⟩ i hi
    have hp := hx.2 t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
    exact ⟨_,hl.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hp),hneg⟩

end LogEuler.Plane.Transfer
