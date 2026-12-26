/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Surface
public import LogEuler.Feed.WingIntegral

/-! Each individual signed scale uses positive physical area with the correct orientation. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


private theorem wing_bound {g : Field} {A G h H R : ℝ} (hf : Rapid g)
    (h₀ : ∀ z, |g z| ≤ A) (ha : 0 < A) (hg : 1 ≤ G)
    (hh : 0 < h) (hH : 0 < H) (hr : 0 < R) (w : Point) (b : Bool)
    (hl : A * G / H + 1022 * A * √h / R ≤
        h * (orientation b * physicalSlice (fun z => g (w+z)) h)) :
    ENNReal.ofReal (h * G / (64 * H)) ≤ volume (wing g w b (A*G / (1024*H)) H R h) := by
  have hg' := zero_lt_one.trans_le hg
  let η := A*G / (1024*H)
  let C := h * G / (64 * H)
  have he : 0 < η := by unfold η; positivity
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨hm,hw⟩ := wing_integral ha he.le hH hr hh hf h₀ w b
  by_contra! hbad
  have hs := (restricted_heat hm hh hc.le hbad.le).2
  have ha' := (hl.trans hw).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by positivity)))
  have hi : 2*A*h * (C / h^2) = 32 * η := by
    unfold C η
    field_simp
    ring
  have heq : A * G / H = 1024 * η := by unfold η; ring
  have h1 : A / (1024 * H) ≤ η :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right ha.le hg) (by positivity)
  have h2 : 0 < A * √h / R := by positivity
  rw [hi,heq] at ha'
  simp only [div_eq_mul_inv] at ha' h1 h2
  linarith only [ha', he, h1, h2]

private theorem long {A R h v : ℝ} (hr : 0 < R) (hh : 0 < h)
    (hv : |v| ≤ A * (2 / √h)) : -(h * (v/R)) ≤ 2 * A * √h / R := by
  have hb := ratio_bound hr le_rfl hr hv
  rw [← mul_neg]
  refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) hh.le).trans_eq ?_
  have hs := sqrt_pos.mpr hh
  field_simp
  rw [sq_sqrt hh.le]
  ring

theorem broad_of_pulse {g : Field} {A G h : ℝ} {x : Point}
    (hf : Rapid g) (ho : OddOdd g) (hA : 1 ≤ A) (h₀ : ∀ z, |g z| ≤ A)
    (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) (hp : Pulse g x A G h) :
    Broad g x A G h := by
  have hh := hp.1.1
  have ha := zero_lt_one.trans_le hA
  have hd := zero_lt_one.trans_le (depth_bounds hx hy).1
  have hr := long_pos hx
  obtain ⟨a,ha',b,hb,he,he'⟩ := slice_ratios hf ho hh hx hy
  have hv := slice_speed hf hA h₀ hh x
  have hn : ‖x‖ = max x.1 x.2 := by simp [Prod.norm_def, abs_of_pos hx, abs_of_pos hy]
  have hl := hp.2
  unfold ratio at hl
  rcases le_total x.2 x.1 with hb' | ha''
  · refine ⟨(x.1,b),true,⟨hb',rfl,hb⟩,wing_bound hf h₀ ha hg hh hd hr _ _ ?_⟩
    have hm := long hx hh ((norm_fst_le _).trans hv)
    rw [he',hn,max_eq_left hb'] at hl
    rw [hn,max_eq_left hb']
    simp only [orientation,ite_true,neg_one_mul,div_eq_mul_inv] at hl hm ⊢
    linarith only [hl,hm]
  · refine ⟨(a,x.2),false,⟨ha'',rfl,ha'⟩,wing_bound hf h₀ ha hg hh hd hr _ _ ?_⟩
    have hm := long hy hh ((norm_snd_le _).trans hv)
    rw [he,hn,max_eq_right ha''] at hl
    rw [hn,max_eq_right ha'']
    simp only [orientation,Bool.false_eq_true,ite_false,one_mul,div_eq_mul_inv] at hl hm ⊢
    linarith only [hl,hm]

end LogEuler.Plane.Feed
