/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module

public import LogEuler.Stability.Core
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! A perturbation of bounded initial slope stays on the smooth slab
of the reference solution. The smallness is measured in the uniform norm. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane

variable {m P : ℝ → ℝ} {f g : Field} {θ η : History}
  {u v : ℝ → Point → Point} {T S B D K L ε : ℝ}

theorem exists_closed_of_cap (hl : Local m) (hc : Continues m) (hf : Rapid f)
    (hT : 0 < T) (ha : ∀ {S : ℝ} {θ : History} {u : ℝ → Point → Point},
      Closed m f S θ u → S ≤ T → ∀ t ∈ Icc 0 S, slope (θ t) ≤ D) :
    ∃ θ u, Closed m f T θ u := by
  by_contra ha'
  have hn : ¬ ∃ θ u, ∀ S : ℝ, 0 < S → Closed m f S θ u := by
    rintro ⟨θ,u,h⟩
    exact ha' ⟨θ,u,h T hT⟩
  obtain ⟨U,hU,θ,u,h,_,hbad⟩ := hc.maximal hl hf hn
  have hUT := le_of_not_gt fun h' => ha' ⟨θ,u,h T ⟨hT,h'⟩⟩
  obtain ⟨r,hr,z,hz⟩ := hbad D
  obtain ⟨S,hS,hSU⟩ := exists_between hr.2
  have hS' := hr.1.trans_lt hS
  have ht : r ∈ Icc 0 S := ⟨hr.1,hS.le⟩
  have hh := h S ⟨hS',hSU⟩
  exact hz.not_ge (((hh.rapid_at ht).le_slope z).trans
    (ha hh (hSU.le.trans hUT) r ht))

theorem sub_slope_bound (hf : Rapid f) (hg : Rapid g)
    (ha : slope f ≤ D) (hb : ∀ z, ‖fderiv ℝ g z‖ ≤ B) :
    slope (f - g) ≤ D + B := by
  apply slope_le
  intro z
  rw [fderiv_sub (hf.1.differentiable (by simp) z)
    (hg.1.differentiable (by simp) z)]
  exact (norm_sub_le _ _).trans (add_le_add ((hf.le_slope z).trans ha) (hb z))

theorem slope_barrier (h : Closed m g S η v)
    (hST : S ≤ T) (hK : 1 ≤ K) (hk : slope g ≤ K) (hL : 0 ≤ L)
    (hD : K * exp (L*T) < D)
    (hv : ∀ s ∈ Icc 0 S, slope (η s) ≤ D →
      ∀ x y, ‖v s x - v s y‖ ≤ L * ‖x-y‖) :
    ∀ s ∈ Icc 0 S, slope (η s) ≤ D := by
  intro s hs
  have hK₀ := zero_le_one.trans hK
  have hT := h.1.le.trans hST
  have hg : Rapid g := by rw [← h.2.1]; exact h.rapid_at ⟨le_rfl,h.1.le⟩
  have hstart : slope (η 0) < D := by
    rw [h.2.1]
    exact (hk.trans (le_mul_of_one_le_right hK₀ (one_le_exp (mul_nonneg hL hT)))).trans_lt hD
  by_contra! hb
  obtain ⟨t,ht,he,hte⟩ := h.first_slope_between le_rfl hs.2 hs.1 hstart hb.le
  have hts := ht.2.trans hs.2
  have hvel (r) (hr : r ∈ Icc 0 t) := hv r ⟨hr.1, hr.2.trans hts⟩ (by
    rcases hr.2.eq_or_lt with hrt | hrt
    · rw [hrt, he]
    · exact (hte r ⟨hr.1,hrt⟩).le)
  have bound := (h.restrict ht.1 hts).gradient_growth hK₀ hL
    (fun x => (hg.le_slope x).trans hk) hvel t ⟨ht.1.le,le_rfl⟩
  exact hD.not_ge ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hts.trans hST) hL)) hK₀).trans' (he.ge.trans (slope_le bound)))

/-- Apply the small-velocity estimate before the first slope crossing.
Continuation then gives the whole closed interval. -/
theorem UniformComparison.stable (hu : UniformComparison m) (hs : LipSmall m)
    (he : LipEstimate m P) (hl : Local m) (hc : Continues m) : StableSlab m := by
  intro f T θ u hf h K ε hK hε
  obtain ⟨C,hC,hcomp⟩ := hu hf h
  obtain ⟨B,hB,hgrad⟩ := h.gradient_bound
  obtain ⟨Z,_,hLip⟩ := he
  let L := |Z * 1 * P (1 + log (1+B))|
  have hL : 0 ≤ L := abs_nonneg _
  have hK₀ := zero_lt_one.trans_le hK
  let D := 1 + K * exp ((ε+L)*T)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD' : K * exp ((ε+L)*T) < D := lt_add_of_pos_left _ zero_lt_one
  obtain ⟨a,ha,hsmall⟩ := hs (D+B) ε (hD.trans (le_add_of_nonneg_right hB.le)) hε
  let δ := min a ε / C
  have hδ : 0 < δ := by unfold δ; positivity
  have hsum : C * δ ≤ min a ε := (mul_div_cancel₀ (min a ε) hC.ne').le
  refine ⟨δ,D,hδ,hD,fun g hg hk hδg => ?_⟩
  have hclose {S : ℝ} {η : History} {v : ℝ → Point → Point}
      (hv : Closed m g S η v) (hST : S ≤ T) (t) (ht : t ∈ Icc 0 S)
      (hb : slope (η t) ≤ D) :
      ∀ x y, ‖(v t x - u t x) - (v t y - u t y)‖ ≤ ε * ‖x-y‖ := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hST⟩
    exact hsmall ((hv.2.2.2.2.2 t ht).2.1.sub (h.2.2.2.2.2 t ht').2.1)
      ((hv.rapid_at ht).sub (h.rapid_at ht'))
      (fun z => (hcomp hg hv hST δ hδ hδg t ht z).trans (hsum.trans (min_le_left _ _)))
      (sub_slope_bound (hv.rapid_at ht) (h.rapid_at ht') hb (hgrad t ht'))
  have hcap {S : ℝ} {η : History} {v : ℝ → Point → Point}
      (hv : Closed m g S η v) (hST : S ≤ T) : ∀ t ∈ Icc 0 S, slope (η t) ≤ D := by
    apply slope_barrier hv hST hK hk (add_nonneg hε.le hL) hD'
    intro t ht hb x y
    have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hST⟩
    have ha := (h.bound_iff ht' zero_le_one).mpr hf.2.2.2.2.2.1
    have hx : ‖u t x - u t y‖ ≤ L * ‖x-y‖ :=
      (hLip (h.2.2.2.2.2 t ht').2.1 (h.rapid_at ht') 1 (1+B) zero_lt_one
        (le_add_of_nonneg_right hB.le) ha (fun z => (hgrad t ht' z).trans
          (by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one)) x y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    rw [add_mul, show v t x - v t y =
      ((v t x - u t x) - (v t y - u t y)) + (u t x - u t y) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hclose hv hST t ht hb x y) hx)
  obtain ⟨η,v,hv⟩ := exists_closed_of_cap hl hc hg.1 h.1 hcap
  refine ⟨η,v,hv,fun t ht => ⟨hcap hv le_rfl t ht,?_,hclose hv le_rfl t ht
    (hcap hv le_rfl t ht)⟩⟩
  exact fun x => (hcomp hg hv le_rfl δ hδ hδg t ht x).trans (hsum.trans (min_le_right _ _))

end LogEuler.Plane
