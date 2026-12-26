/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Lower
public import LogEuler.Precision.Upper
public import LogEuler.Precision.Propagation

/-! Fix the reference, then implant a horizontal maximum inside the persistent ball. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

theorem curve_of_backgrounds (hv : Backgrounds) (hi : Implant) : ExactSlabs := by
  obtain ⟨c,C,M₀,hc,hC,hm,h⟩ := select hv
  refine ⟨c,C,M₀,hc,hC,hm,fun M hM => ?_⟩
  obtain ⟨d,hd,H,hH,hw⟩ := h M hM
  have hm' := (one_lt_exp_iff.mpr zero_lt_one).trans_le (hm.trans hM)
  have hl := log_pos hm'
  have hm₀ := zero_lt_one.trans hm'
  have hd' := (mul_pos hc (pow_pos hl 2)).trans_le hd.1
  have hH' := zero_lt_one.trans_le hH
  refine ⟨d,hd,fun S ε hS he => ?_⟩
  obtain ⟨L,hL,hs⟩ := robust (H := H) hS hm'.le
  let B := (1+H+M) * S * exp (L*S)
  have hB : 0 < B := by unfold B; positivity
  let q := min (d/2) (min (ε/3) ((M/2)/B))
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < d := (min_le_left _ _).trans_lt (half_lt_self hd')
  have hq₂ : q ≤ min (ε/3) ((M/2)/B) := min_le_right _ _
  have hq₃ : 3*q ≤ ε := by linarith only [hq₂.trans (min_le_left _ _)]
  have hq₄ : ((1+H+M)*q) * S * exp (L*S) ≤ M/2 := by
    rw [show (1+H+M)*q*S*exp (L*S) = q * B by unfold B; ring]
    exact (le_div_iff₀ hB).mp (hq₂.trans (min_le_right _ _))
  obtain ⟨δ,hδ,hs'⟩ := hs q hq
  obtain ⟨A,hA,ha⟩ := hw δ hδ.1
  have hA' := hA.1.1
  obtain ⟨R,hR,hr⟩ := box_of_datum hA' hq hq₁ (ha.trans hδ.2)
  obtain ⟨r,hr₀,hr'⟩ := exists_between (by positivity : 0 < R/exp (L*S))
  have hR' : exp (L*S) * r < R := by
    rw [mul_comm]
    exact (lt_div_iff₀ (exp_pos _)).mp hr'
  obtain ⟨f,hf,hM',hf',hf'',hb⟩ := hi hA' hm₀ hA.1.2.1 hδ.1 hr₀
  obtain ⟨θ,u,hθ,hg,hn⟩ := hs' hA hf hM'.le hf'
  obtain ⟨hlocal,hcompress,hstrain⟩ := hn.transfer hA' hθ hR hr hq hq₃
  have ha' : Control A (M/2) H q :=
    ⟨⟨hA',hA.1.2.1,fun x => (hA.1.2.2 x).trans hδ.2⟩,hA.2.1,
      fun x y => (hA.2.2 x y).trans (mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg _))⟩
  have hforce := hn.forcing ha' hH'.le hm₀.le
  have hlo := exact_lower hθ hf.2.2.1 hL hg hcompress hR' hb
  have hup := exact_upper hθ hf.2.2.1 hL hg hlocal (add_nonneg hd'.le he.le)
    hR' hr₀ hm₀ hM'.le hA'.1 hA.1.2.1 hf'' (by positivity) hq₄ hforce
  exact ⟨f,θ,u,hf,hM',hθ,hn.quiet (by linarith only [hq,hq₃]),
    fun t ht => ⟨hstrain t ht,hlo t ht,hup t ht⟩⟩

end LogEuler.Plane.Precision
