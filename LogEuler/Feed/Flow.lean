/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Rate
public import LogEuler.Feed.Compare
public import LogEuler.Feed.Weight

/-! Depth and transported amplitude along the same material trajectory. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {f : Field} {u : ℝ → Point → Point} {θ : History}
  {T A t : ℝ} {X : ℝ → Point} {G : ℝ → ℝ}

def coordRate (x v : Point) : ℝ :=
  2 * (v.1 / (1+x.1)) + 2 * (v.2 / (1+x.2)) - ratio x v

def cost : ℝ := rateConst + 16 * √π

theorem cost_pos : 0 < cost := by
  have := rateConst_pos
  unfold cost
  positivity

theorem depth_deriv (hw : Characteristic u T X) (ht : t ∈ Ioo 0 T)
    (hx : 0 < (X t).1) (hy : 0 < (X t).2) :
    HasDerivAt (fun s => depth (X s)) (coordRate (X t) (u t (X t))) t := by
  have hx' := hw.first_derivative t ht
  have hy' := hw.second_derivative t ht
  have h1 := ((((hx'.const_add 1).log (by positivity)).const_mul 2).sub
    (hx'.log hx.ne')).const_add 1
  have h2 := (((hy'.const_add 1).log (by positivity)).const_mul 2).sub (hy'.log hy.ne')
  exact (h1.add h2).congr_deriv (by unfold coordRate ratio; ring)

theorem depth_continuous (hw : Characteristic u T X)
    (hx : ∀ s ∈ Icc 0 T, 0 < (X s).1 ∧ 0 < (X s).2) :
    ContinuousOn (fun s => depth (X s)) (Icc 0 T) := by
  have h1 := hw.1.fst
  have h2 := hw.1.snd
  have a := (continuousOn_const (c := (1 : ℝ)) |>.add h1).log
    (fun s hs => (add_pos zero_lt_one (hx s hs).1).ne')
  have b := (continuousOn_const (c := (1 : ℝ)) |>.add h2).log
    (fun s hs => (add_pos zero_lt_one (hx s hs).2).ne')
  exact (continuousOn_const.add ((continuousOn_const.mul a).sub
    (h1.log (fun s hs => (hx s hs).1.ne')))).add
      ((continuousOn_const.mul b).sub (h2.log (fun s hs => (hx s hs).2.ne')))

theorem depth_rate {x : Point} {v : Point → Point} {g : ℝ}
    (hv : Velocity single f v) (hf : Rapid f) (ho : OddOdd f)
    (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hg : 1 ≤ g) (hw : Probe f x (exp g)) (hx : 0 < x.1) (hy : 0 < x.2) :
    coordRate x (v x) ≤ cost * A * g * depth x := by
  have h1 := (neg_le_abs _).trans (product_rate hv hf ho hA h₀ hg hw hx hy)
  have hv' := speed hv hf hA h₀ x
  have hx' : (v x).1 / (1+x.1) ≤ 4 * √π * A := by
    have hu : |(v x).1| ≤ 4 * √π * A := (norm_fst_le _).trans hv'
    exact (div_le_iff₀ (by positivity : 0 < 1+x.1)).mpr ((le_abs_self _).trans
      (hu.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hu) (by linarith))))
  have hy' : (v x).2 / (1+x.2) ≤ 4 * √π * A := by
    have hu : |(v x).2| ≤ 4 * √π * A := (norm_snd_le _).trans hv'
    exact (div_le_iff₀ (by positivity : 0 < 1+x.2)).mpr ((le_abs_self _).trans
      (hu.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hu) (by linarith))))
  have hA' := zero_lt_one.trans_le hA
  have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 16 * √π * A)
    (one_le_mul_of_one_le_of_one_le hg (depth_bounds hx hy).1)
  unfold coordRate cost
  linarith only [h1,hx',hy',h2]

theorem depth_growth (h : Closed single f T θ u) (ho : OddOdd f) (hA : 1 ≤ A)
    (h₀ : ∀ z, |f z| ≤ A) (hG : ContinuousOn G (Icc 0 T)) (hg : ∀ s ∈ Icc 0 T, 1 ≤ G s)
    (ht : ∀ s ∈ Icc 0 T, Probe (θ s) (X s) (exp (G s)))
    (hw : Characteristic u T X) (hx : ∀ s ∈ Icc 0 T, 0 < (X s).1 ∧ 0 < (X s).2) :
    exp (-(cost * A) * (∫ s in (0:ℝ)..T, G s)) * depth (X T) ≤ depth (X 0) := by
  apply growth (D := fun s => coordRate (X s) (u s (X s))) hG (depth_continuous hw hx) _
    _ (show T ∈ Icc 0 T from ⟨h.1.le,le_rfl⟩)
  all_goals
    intro s hs
    have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    obtain ⟨hx',hy'⟩ := hx s hs'
    first
    | exact depth_deriv hw hs hx' hy'
    | exact depth_rate (h.2.2.2.2.2 s hs').2.1 (h.rapid_at hs')
        (h.parity unique_single ho hs').1 hA
        ((h.bound_iff hs' (zero_le_one.trans hA)).mpr h₀) (hg s hs') (ht s hs') hx' hy'

end LogEuler.Plane.Feed

