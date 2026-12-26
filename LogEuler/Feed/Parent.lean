/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Layer

/-! Every sufficiently deep carrier supplies a fresh junction on the same interval. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


variable {T a A B L t : ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point}

private theorem cutoff {w D : ℝ} (hB : 1 ≤ B) (hl : 1 ≤ L)
    (hw : 0 < w) (hb : w ≤ B) (hD : D = B * exp (L+1)) :
    (1 + log (B/w))^2 + (L^2 + L) ≤ (1 + log (D/w))^2 := by
  have hp := zero_lt_one.trans_le hB
  have hn := log_nonneg ((one_le_div hw).mpr hb)
  rw [hD, mul_div_right_comm, log_mul (div_pos hp hw).ne' (exp_pos _).ne', log_exp]
  nlinarith only [mul_nonneg (zero_le_one.trans hl) hn,hn,hl]

private theorem at_level {r c H : ℝ} (hc : 0 < c) (hs : T-t ≤ c)
    (hH : 1 ≤ H) (hr : c * (L^2 + L) < r)
    (he : budgetValue 0 c T t H = r) : L ≤ H := by
  simp only [budgetValue,Nat.zero_add,pow_one] at he
  by_contra! hh
  have h : c * (H^2 + H) < c * (L^2 + L) :=
    mul_lt_mul_of_pos_left (by gcongr) hc
  linarith only [he,h,hr,mul_le_mul_of_nonneg_right hs (sq_nonneg H)]

theorem build_link (hA : 1 ≤ A) (hAB : A ≤ B)
    (ho : OddOdd f) (hf : ∀ z, |f z| ≤ A) (hs : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    (ha : 0 < a) (haT : T-a ≤ coefficient A 1)
    (htail : ∀ s ∈ Ioo a T, 1 ≤ coefficient A 1 / (8 * (T-s)))
    (hb : Depleted (θ a) B 1) :
    ∃ D : ℝ, B+1 ≤ D ∧ Link θ u T a A (coefficient A 1) B D := by
  obtain ⟨L,hL,h₀⟩ := supply_layer hA hAB
  have hB := hA.trans hAB
  have hc := coefficient_pos hA 1
  let D := B * exp (L+1)
  refine ⟨D,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (L+1)) (zero_le_one.trans hB)
    unfold D
    linarith only [hh,mul_le_mul_of_nonneg_left hL (zero_le_one.trans hB),hB]
  intro t ht x hi
  obtain ⟨hx,hy,hz,hi⟩ := hi
  have ht₀ := ha.trans ht.1
  have h := hs t ⟨ht₀,ht.2⟩
  have htt : t ∈ Icc 0 t := ⟨ht₀.le,le_rfl⟩
  obtain ⟨X,hX,he,hp⟩ := carrier h ho hx hy hz
  subst x
  have hcons (s : ℝ) (hs : s ∈ Icc 0 t) : θ s (X s) = θ t (X t) := by
    rw [h.conserved hX hs,h.conserved hX htt]
  refine ⟨X,hX,rfl,fun s h₁ => ⟨(hp s h₁).1,(hp s h₁).2,hcons s h₁⟩,?_⟩
  intro r h₁ h₂
  have hw := ((h.bound_iff htt (zero_le_one.trans hA)).mpr hf (X t)).trans hAB
  have hcut := cutoff hB hL (abs_pos.mpr hz) hw (show D = _ from rfl)
  have hcut' := (mul_le_mul_of_nonneg_left hcut hc.le).trans_lt h₁
  have hi' : a ∈ Icc 0 t := ⟨ha.le,ht.1.le⟩
  have hca := hcons a hi'
  have hlow := anchor_cost (hp a hi').1 (hp a hi').2 hB hb (by rw [hca]; exact hz) hc haT
  rw [hca] at hlow
  have hhigh : coefficient A 1 * (-log (min (X t).1 (X t).2)) ≤
      budgetValue 0 (coefficient A 1) T t (depth (X t)) := by
    simp only [budgetValue,Nat.zero_add,pow_one]
    exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (by linarith only [(depth_bounds hx hy).2.2]) hc.le)
  have hleft := hlow.trans_lt ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ L^2 + L)) hc.le).trans_lt hcut')
  obtain ⟨s,hs',he,hl,hg,_,_⟩ := contact hA h ho hf hX hp ha.le ht.1 ht.2.le haT
    hleft (h₂.trans_le hhigh)
  have hs₀ : s ∈ Icc 0 t := ⟨(ha.trans hs'.1).le,hs'.2.le⟩
  obtain ⟨hx',hy'⟩ := hp s hs₀
  have hst := hs'.2.trans ht.2
  have hh := (depth_bounds hx' hy').1
  have hle : L ≤ depth (X s) := at_level hc
    (by linarith only [haT,hs'.1]) hh
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hc.le).trans_lt hcut') he
  refine ⟨s,hs',he,hl,?_⟩
  norm_num only [Nat.cast_ofNat]
  exact h₀ (h.2.2.2.2.2 s hs₀).2.1 (h.rapid_at hs₀) (h.parity unique_single ho hs₀).1
    ((h.bound_iff hs₀ (zero_le_one.trans hA)).mpr hf) hx' hy' hle (htail s ⟨hs'.1,hst⟩)
    (rate_large hA (zero_lt_one.trans_le hh) (sub_pos.mpr hst) hg)

end LogEuler.Plane.Feed
