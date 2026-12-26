/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Stages
public import LogEuler.Feed.WingPoint

/-! Actual material is present whenever the measured compression exceeds the discarded charge. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


theorem high_origin {g : Field} {v : Point → Point} {B C : ℝ}
    (ho : OddOdd g) (hr : Represents g v B C) (hh : C < |-(fderiv ℝ v 0 (1,0)).1|) :
    ∃ x : Point, 0 < x.1 ∧ 0 < x.2 ∧ deep g B x ≠ 0 := by
  have hpos : ∃ z : Point, deep g B z ≠ 0 := by
    by_contra! hall
    have hz : ∀ p, mixtureValue (deep g B) p = 0 := by
      intro p
      simp [mixtureValue,physicalSlice,hall]
    have he := hr.2.2.2
    simp only [hz, integral_zero, sub_zero] at he
    exact hh.not_ge he
  obtain ⟨z,hz⟩ := hpos
  obtain ⟨hne,hb⟩ := selected hz
  have hn : z.1 * z.2 ≠ 0 := fun e => hne (ho.vanish e)
  refine ⟨(|z.1|,|z.2|),abs_pos.mpr (left_ne_zero_of_mul hn),
    abs_pos.mpr (right_ne_zero_of_mul hn),?_⟩
  have he := fold_abs ho z
  have hn' : ‖((|z.1|,|z.2|) : Point)‖ = ‖z‖ := by simp [Prod.norm_def]
  have hv : g (|z.1|,|z.2|) ≠ 0 := abs_pos.mp (he.symm ▸ abs_pos.mpr hne)
  simp [deep,quiet,he,hn',hb.not_ge,hv]

end LogEuler.Plane.Feed
