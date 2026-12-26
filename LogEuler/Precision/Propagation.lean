/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Selection
public import LogEuler.Precision.Origin

/-! Transport against slowly varying, compact steady approximations. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

variable {M S H D q L d ε : ℝ} {A f : Field} {θ : History} {u : ℝ → Point → Point}

def Near (A : Field) (θ : History) (u : ℝ → Point → Point) (S q : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, (∀ x, |θ t x - A x| ≤ q) ∧
    (∀ x, ‖u t x - vel A x‖ ≤ q) ∧
    ∀ x y, ‖(u t x - vel A x) - (u t y - vel A y)‖ ≤ q * ‖x-y‖

theorem Near.quiet (hn : Near A θ u S q) (he : 2*q ≤ ε) : Quiet ε S θ u := by
  intro s hs t ht
  obtain ⟨ha,hb,hc⟩ := hn s hs
  obtain ⟨ha',hb',hc'⟩ := hn t ht
  refine ⟨?_,?_,?_⟩
  · intro x
    have h := abs_sub_le (θ s x) (A x) (θ t x)
    rw [abs_sub_comm (A x)] at h
    linarith only [h, ha x, ha' x,he]
  · intro x
    rw [show u s x - u t x = (u s x - vel A x) - (u t x - vel A x) by abel]
    exact (norm_sub_le_of_le (hb x) (hb' x)).trans (by linarith)
  intro x y
  rw [show (u s x - u t x) - (u s y - u t y) =
    ((u s x - vel A x) - (u s y - vel A y)) - ((u t x - vel A x) - (u t y - vel A y)) by abel]
  refine (norm_sub_le_of_le (hc x y) (hc' x y)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem Near.forcing (hn : Near A θ u S q)
    (hA : Control A (M/2) H q) (hH : 0 ≤ H) (hm : 0 ≤ M) :
    Forcing A u S ((1+H+M)*q) := by
  intro t ht x y
  obtain ⟨_,hb,hc⟩ := hn t ht
  have hr := hA.1.1.1
  have hk : ‖fderiv ℝ A y‖ ≤ M := (hr.le_slope y).trans (hA.1.2.1.trans (by linarith))
  let D := fderiv ℝ A
  let w (z) := u t z - vel A z
  have heq : D x (u t x) - D y (u t y) =
      (Residual A x - Residual A y) + ((D x - D y) (w x) + D y (w x - w y)) := by
    rw [show (D x - D y) (w x) = D x (w x) - D y (w x) from rfl]
    simp only [D,w,Residual,map_sub]
    ring
  have hb' : |(D x - D y) (w x)| ≤ H * ‖x-y‖ * q := by
    rw [← Real.norm_eq_abs]
    exact ((D x - D y).le_opNorm _).trans
      (mul_le_mul (hA.2.1 x y) (hb x) (norm_nonneg _) (by positivity))
  have hc' : |D y (w x - w y)| ≤ M * (q * ‖x-y‖) := by
    rw [← Real.norm_eq_abs]
    exact ((D y).le_opNorm _).trans (mul_le_mul hk (hc x y) (norm_nonneg _) hm)
  change |D x (u t x) - D y (u t y)| ≤ _
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add (hA.2.2 x y)
    ((abs_add_le _ _).trans (add_le_add hb' hc'))).trans_eq ?_)
  ring

/-- Choose the global speed of separation without using the eventual tolerance. -/
theorem robust (hS : 0 < S) (hM : 1 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q : ℝ, 0 < q → ∃ δ ∈ Ioc (0:ℝ) q,
      ∀ {A f : Field}, Control A (M/2) H δ → Datum f → slope f ≤ M →
        (∀ x, |f x - A x| ≤ δ) →
          ∃ θ u, Closed single f S θ u ∧ GlobalLip u S L ∧ Near A θ u S q := by
  have hM' := zero_le_one.trans hM
  obtain ⟨δ₀,D,hδ₀,hD,hsolve⟩ := shadow S M 1 hS hM zero_lt_one
  obtain ⟨Z,_,hLip⟩ := single_estimate
  refine ⟨|Z * 1 * logScale 1 (1 + log D)|,abs_nonneg _,?_⟩
  intro q hq
  obtain ⟨a,ha,hsmall⟩ := single_small (D+M) q (by linarith) hq
  let b := min q (min a (q / (4*√π)))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d,hd,hcomp⟩ := comparison S M b hS hM hb
  let δ := min q (min d δ₀)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have h₂ : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ,⟨hδ,min_le_left _ _⟩,?_⟩
  intro A f hA hf hk hfa
  obtain ⟨⟨hA',hK,hδ'⟩,-⟩ := hA
  have hK' : slope A ≤ M := by linarith
  obtain ⟨θ,u,h,hsl⟩ := hsolve (A := A) ⟨hA',hK',fun x => (hδ' x).trans h₁⟩
    hf hk (fun x => (hfa x).trans h₁)
  have hug (t) (ht : t ∈ Icc 0 S) := (h.2.2.2.2.2 t ht).2.1
  have hgrad (t) (ht : t ∈ Icc 0 S) (z) := ((h.rapid_at ht).le_slope z).trans (hsl t ht).1
  refine ⟨θ,u,h,?_,?_⟩
  · intro t ht x y
    have hu := (h.bound_iff ht zero_le_one).mpr hf.2.2.2.2.1
    exact (hLip (hug t ht) (h.rapid_at ht) 1 D zero_lt_one hD hu
      (by rw [one_mul]; exact hgrad t ht) x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  intro t ht
  have hc := hcomp (A := A) ⟨hA',hK',fun x => (hδ' x).trans h₂⟩
    hf (fun x => (hfa x).trans h₂) h le_rfl t ht
  have hv : Velocity single A (vel A) := hA'.1.single_convolution
  have hm : b ≤ min a (q / (4*√π)) := min_le_right _ _
  refine ⟨fun x => (hc x).trans (min_le_left _ _),fun x =>
    ((hug t ht).single_difference hv (h.rapid_at ht) hA'.1 hb.le hc x).trans ?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*√π)).mp (hm.trans (min_le_right _ _))
  exact hsmall ((hug t ht).sub hv) ((h.rapid_at ht).sub hA'.1)
    (fun z => (hc z).trans (hm.trans (min_le_left _ _)))
    (sub_slope_bound (h.rapid_at ht) hA'.1 (hsl t ht).1 (fun z => (hA'.1.le_slope z).trans hK'))

def Box (A : Field) (d q R : ℝ) : Prop :=
  ∀ x : Point, ‖x‖ ≤ R → ‖fderiv ℝ (vel A) x‖ ≤ d + 2*q ∧
    d - 2*q ≤ -(fderiv ℝ (vel A) x (1,0)).1

theorem box_of_datum (hA : Datum A) (hq : 0 < q) (hd : q < d)
    (ha : |-(fderiv ℝ (vel A) 0 (1,0)).1 - d| ≤ q) : ∃ R : ℝ, 0 < R ∧ Box A d q R := by
  have hv : Velocity single A (vel A) := hA.1.single_convolution
  obtain ⟨R,hR,hw⟩ := origin_box hA.1 hA.2.2.1 hv
    (by linarith only [(abs_le.mp ha).1,hd]) hq
  refine ⟨R,hR,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := hw x hx
  constructor
  · linarith only [(abs_le.mp ha).2,hl]
  · linarith only [(abs_le.mp ha).1,hu]

theorem Near.transfer {R : ℝ} (hn : Near A θ u S q)
    (hA : Datum A) (h : Closed single f S θ u) (hR : 0 < R)
    (hb : Box A d q R) (hq : 0 < q) (he : 3*q ≤ ε) :
    LocalLip u S R (d+ε) ∧ Compress u S R (d-ε) ∧
      ∀ t ∈ Icc 0 S, |-(fderiv ℝ (u t) 0 (1,0)).1 - d| ≤ ε := by
  have hv : Velocity single A (vel A) := hA.1.single_convolution
  have hdv := (hv.smooth_single hA.1.moments).differentiable (by simp)
  have hdu (t) (ht : t ∈ Icc 0 S) :=
    ((h.2.2.2.2.2 t ht).2.1.smooth_single (h.rapid_at ht).moments).differentiable (by simp)
  have ht' (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) (hx : ‖x‖ ≤ R) :
      ‖fderiv ℝ (u t) x‖ ≤ d + ε ∧ d - ε ≤ -(fderiv ℝ (u t) x (1,0)).1 := by
    have hd := op_le_of_rate (v := u t - vel A) hq.le (hn t ht).2.2 x
    rw [fderiv_sub (hdu t ht x) (hdv x)] at hd
    obtain ⟨hu,hl⟩ := hb x hx
    constructor
    · have ha := norm_sub_norm_le (fderiv ℝ (u t) x) (fderiv ℝ (vel A) x)
      linarith only [ha,hd,hu,he]
    have he' := (direction_le _).trans hd
    change |(fderiv ℝ (u t) x (1,0)).1 - (fderiv ℝ (vel A) x (1,0)).1| ≤ q at he'
    linarith only [he,hl,(abs_le.mp he').2]
  refine ⟨?_,fun t ht x hx => (ht' t ht x hx).2,?_⟩
  · intro t ht x hx y hy
    have hmem (z : Point) : z ∈ Metric.closedBall (0:Point) R ↔ ‖z‖ ≤ R := by
      rw [Metric.mem_closedBall,dist_zero_right]
    exact (convex_closedBall (0:Point) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdu t ht z) (fun z hz => (ht' t ht z ((hmem z).mp hz)).1)
      ((hmem y).mpr hy) ((hmem x).mpr hx)
  intro t ht
  obtain ⟨h₁,h₂⟩ := ht' t ht 0 (by simpa using hR.le)
  have h₃ := (neg_le_abs _).trans ((direction_le _).trans h₁)
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₃]⟩

end LogEuler.Plane.Precision
