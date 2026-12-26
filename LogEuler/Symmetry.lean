/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Uniqueness
public import LogEuler.Accumulation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane

/-- Reflect the first coordinate for `true`, the second for `false`. -/
def axisFlip (b : Bool) : Point ≃ₗᵢ[ℝ] Point where
  toFun x := if b then (-x.1, x.2) else (x.1, -x.2)
  invFun x := if b then (-x.1, x.2) else (x.1, -x.2)
  left_inv x := by cases b <;> simp
  right_inv x := by cases b <;> simp
  map_add' x y := by cases b <;> simp [Prod.mk_add_mk, add_comm]
  map_smul' c x := by cases b <;> simp [Prod.smul_mk]
  norm_map' x := by cases b <;> simp [Prod.norm_def]

@[simp] theorem axisFlip_first (x : Point) : axisFlip true x = (-x.1, x.2) := rfl
@[simp] theorem axisFlip_second (x : Point) : axisFlip false x = (x.1, -x.2) := rfl

@[simp] theorem axisFlip_twice (b : Bool) (x : Point) : axisFlip b (axisFlip b x) = x := by
  cases b <;> simp

theorem axisFlip_volume (b : Bool) : MeasurePreserving (axisFlip b) volume volume := by
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hi := MeasurePreserving.id (volume : Measure ℝ)
  cases b
  · exact hi.prod hn
  · exact hn.prod hi

theorem dot_axisFlip (b : Bool) (x y : Point) :
    dot (axisFlip b x) (axisFlip b y) = dot x y := by
  cases b <;> simp [dot]

/-- Rotation by a quarter-turn anticommutes with a coordinate reflection.
This also verifies the zero-frequency convention. -/
theorem drift_axisFlip (b : Bool) (m : ℝ → ℝ) (k : Point) :
    axisFlip b (drift m (axisFlip b k)) = -drift m k := by
  cases b <;> simp [drift, Prod.smul_mk]

/-- The scalar has a minus sign under the orientation reversing change of variables. -/
def reflected (b : Bool) (f : Field) : Field := -(f ∘ axisFlip b)

theorem transform_reflected (b : Bool) (f : Field) (k : Point) :
    transform (reflected b f) k = -transform f (axisFlip b k) := by
  have hp := axisFlip_volume b
  have he : MeasurableEmbedding (axisFlip b) := (axisFlip b).toHomeomorph.measurableEmbedding
  have hd (x : Point) : dot k x = dot (axisFlip b k) (axisFlip b x) := (dot_axisFlip b k x).symm
  apply Prod.ext
  · change (∫ x, -(f (axisFlip b x)) * Real.cos (dot k x)) =
      -(∫ x, f x * Real.cos (dot (axisFlip b k) x))
    simp_rw [hd, neg_mul]
    rw [integral_neg, hp.integral_comp he (fun x => f x * Real.cos (dot (axisFlip b k) x))]
  · change (∫ x, -(-(f (axisFlip b x)) * Real.sin (dot k x))) =
      -(∫ x, -(f x * Real.sin (dot (axisFlip b k) x)))
    simp_rw [hd, neg_mul, neg_neg]
    rw [integral_neg, neg_neg, hp.integral_comp he (fun x => f x * Real.sin (dot (axisFlip b k) x))]

theorem wave_reflected (b : Bool) (m : ℝ → ℝ) (f : Field) (x k : Point) :
    wave m (reflected b f) x k = axisFlip b (wave m f (axisFlip b x) (axisFlip b k)) := by
  simp only [wave, transform_reflected, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add,
    neg_neg, dot_axisFlip]
  rw [map_smul, drift_axisFlip, neg_smul, smul_neg, neg_neg]

variable {m : ℝ → ℝ} {f : Field} {T t : ℝ} {θ : History}
  {u : ℝ → Point → Point}

/-- Exact covariance, with integrability of the transformed Fourier integrals. -/
theorem Velocity.reflect {v : Point → Point} (h : Velocity m f v) (b : Bool) :
    Velocity m (reflected b f) (fun x => axisFlip b (v (axisFlip b x))) := by
  have hp := axisFlip_volume b
  have he : MeasurableEmbedding (axisFlip b) := (axisFlip b).toHomeomorph.measurableEmbedding
  have hi {g : Point → ℝ} (hg : Integrable g) : Integrable (g ∘ axisFlip b) :=
    (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
  refine ⟨(hi h.1).neg, ?_, ?_⟩
  · intro k
    obtain ⟨hc, hs⟩ := h.2.1 (axisFlip b k)
    constructor
    · simpa only [Function.comp_def, dot_axisFlip, reflected, Pi.neg_def, neg_mul]
        using (hi hc).neg
    · simpa only [Function.comp_def, dot_axisFlip, reflected, Pi.neg_def, neg_mul, neg_neg]
        using (hi hs).neg
  · intro x
    obtain ⟨hw, hv⟩ := h.2.2 (axisFlip b x)
    have hw' := (hp.integrable_comp hw.aestronglyMeasurable).mpr hw
    have heq : wave m (reflected b f) x = fun k =>
        (axisFlip b).toContinuousLinearEquiv (wave m f (axisFlip b x) (axisFlip b k)) :=
      funext (wave_reflected b m f x)
    rw [heq]
    refine ⟨(axisFlip b).toContinuousLinearEquiv.integrable_comp_iff.mpr hw', ?_⟩
    dsimp only
    rw [(axisFlip b).toContinuousLinearEquiv.integral_comp_comm
      (fun k => wave m f (axisFlip b x) (axisFlip b k)),
      hp.integral_comp he (wave m f (axisFlip b x)), hv, map_smul]
    rfl

/-- Equivariance of the full problem, including one-sided time derivatives
and uniform spatial Schwartz bounds. -/
theorem Closed.reflect (h : Closed m f T θ u) (b : Bool) :
    Closed m (reflected b f) T (fun s => reflected b (θ s))
      (fun s x => axisFlip b (u s (axisFlip b x))) := by
  let S : ℝ × Point → ℝ × Point := fun p => (p.1, axisFlip b p.2)
  have hd : ContDiff ℝ ∞ S :=
    contDiff_fst.prodMk ((axisFlip b).contDiff.comp contDiff_snd)
  have hs : MapsTo S (Icc 0 T ×ˢ (univ : Set Point)) (Icc 0 T ×ˢ univ) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  refine ⟨h.1, congrArg (reflected b) h.2.1, (h.2.2.1.comp hd.contDiffOn hs).neg,
    (axisFlip b).contDiff.comp_contDiffOn (h.2.2.2.1.comp hd.contDiffOn hs), ?_, ?_⟩
  · intro a n
    obtain ⟨C, hc⟩ := h.2.2.2.2.1 a n
    refine ⟨C, fun s ht z => ?_⟩
    change (1 + ‖z‖) ^ a * ‖iteratedFDeriv ℝ n (-(θ s ∘ axisFlip b)) z‖ ≤ C
    rw [iteratedFDeriv_neg_apply, norm_neg, (axisFlip b).norm_iteratedFDeriv_comp_right]
    simpa only [(axisFlip b).norm_map] using hc s ht (axisFlip b z)
  · intro s ht
    obtain ⟨hθ, hu, hp⟩ := h.2.2.2.2.2 s ht
    refine ⟨(hθ.comp (axisFlip b).contDiff).neg, hu.reflect b, ?_⟩
    intro z
    have hD := ((hθ.differentiable (by simp)) (axisFlip b z)).hasFDerivAt
    have hF := (hD.comp z (axisFlip b).hasFDerivAt).neg.fderiv
    change HasDerivWithinAt (-(fun r => θ r (axisFlip b z)))
      (-(fderiv ℝ (-(θ s ∘ axisFlip b)) z (axisFlip b (u s (axisFlip b z))))) (Icc 0 T) s
    rw [hF]
    change HasDerivWithinAt _ (-(-fderiv ℝ (θ s) (axisFlip b z)
      (axisFlip b (axisFlip b (u s (axisFlip b z)))))) (Icc 0 T) s
    rw [axisFlip_twice]
    exact (hp (axisFlip b z)).neg

/-- Oddness in each coordinate separately. -/
def OddOdd (f : Field) : Prop :=
  ∀ x y : ℝ, f (-x, y) = -f (x, y) ∧ f (x, -y) = -f (x, y)

theorem OddOdd.reflect_eq (hf : OddOdd f) (b : Bool) : reflected b f = f := by
  funext z
  cases b
  · change -f (z.1, -z.2) = f z
    rw [(hf z.1 z.2).2, neg_neg]
  · change -f (-z.1, z.2) = f z
    rw [(hf z.1 z.2).1, neg_neg]

theorem OddOdd.vanish (hf : OddOdd f) {z : Point} (hz : z.1 * z.2 = 0) : f z = 0 := by
  rcases z with ⟨x, y⟩
  rcases mul_eq_zero.mp (show x * y = 0 from hz) with he | he
  · subst x
    have hh := (hf 0 y).1
    rw [neg_zero] at hh
    linarith
  · subst y
    have hh := (hf x 0).2
    rw [neg_zero] at hh
    linarith

/-- Velocity is equivariant and the scalar is odd under each reflection. -/
theorem Closed.parity (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    (ht : t ∈ Icc 0 T) :
    OddOdd (θ t) ∧ ∀ b : Bool, ∀ z, u t (axisFlip b z) = axisFlip b (u t z) := by
  have hh (b : Bool) : (∀ z, θ t (axisFlip b z) = -θ t z) ∧
      (∀ z, u t (axisFlip b z) = axisFlip b (u t z)) := by
    have hr := h.reflect b
    rw [hf.reflect_eq b] at hr
    obtain ⟨hs, hv⟩ := hu f T _ _ θ u hr h t ht
    constructor
    · intro z
      have he : -θ t (axisFlip b z) = θ t z := congrFun hs z
      exact neg_eq_iff_eq_neg.mp he
    · intro z
      have he : axisFlip b (u t (axisFlip b z)) = u t z := congrFun hv z
      rw [← he, axisFlip_twice]
  exact ⟨fun x y => ⟨(hh true).1 (x, y), (hh false).1 (x, y)⟩, fun b => (hh b).2⟩

/-- The velocity has zero normal component along each coordinate axis. -/
theorem Closed.axes (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    (ht : t ∈ Icc 0 T) (r : ℝ) : (u t (0, r)).1 = 0 ∧ (u t (r, 0)).2 = 0 := by
  have hpar := (h.parity hu hf ht).2
  constructor
  · have he := congrArg Prod.fst (hpar true (0, r))
    simp only [axisFlip_first, neg_zero] at he
    linarith
  · have he := congrArg Prod.snd (hpar false (r, 0))
    simp only [axisFlip_second, neg_zero] at he
    linarith

theorem Closed.stagnation (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    (ht : t ∈ Icc 0 T) : u t 0 = 0 := by
  have hp := h.axes hu hf ht 0
  exact Prod.ext hp.1 hp.2

theorem Closed.origin_characteristic (h : Closed m f T θ u) (hu : Unique m)
    (hf : OddOdd f) : Characteristic u T (fun _ => 0) := by
  refine ⟨continuousOn_const, fun s hs => ?_⟩
  rw [h.stagnation hu hf (Ioo_subset_Icc_self hs)]
  exact hasDerivAt_const s 0

/-- A particle with a nonzero initial value never lies on an axis.
Only oddness and uniqueness enter, with no condition on signs. -/
theorem Closed.off_axes (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    {X : ℝ → Point} (hX : Characteristic u T X) (hne : f (X 0) ≠ 0)
    (ht : t ∈ Icc 0 T) : (X t).1 * (X t).2 ≠ 0 := by
  intro he
  exact hne ((h.conserved hX ht).symm.trans ((h.parity hu hf ht).1.vanish he))

/-- Recover a nonzero particle, then apply the intermediate value theorem
to the product of its coordinates and its constant scalar value. -/
theorem Closed.strict_sign (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    (ha : agrees f) (ht : t ∈ Icc 0 T) {z : Point} (hz : θ t z ≠ 0) :
    0 < z.1 * z.2 * θ t z := by
  obtain ⟨X, hX, rfl⟩ := h.characteristic_nonzero ht hz
  rw [h.conserved hX ht] at hz ⊢
  let g : ℝ → ℝ := fun s => (X s).1 * (X s).2 * f (X 0)
  have hg : ContinuousOn g (Icc 0 t) :=
    ((hX.1.fst.mul hX.1.snd).mul continuousOn_const).mono (Icc_subset_Icc_right ht.2)
  by_contra! hn
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' ht.1 hg
    (show (0 : ℝ) ∈ Icc (g t) (g 0) from ⟨hn, ha (X 0)⟩)
  exact (mul_ne_zero (h.off_axes hu hf hX hz (Icc_subset_Icc_right ht.2 hs)) hz) hzero

/-- Preservation of odd-odd symmetry, the weak quadrant sign and
the stagnation point for the exact planar Fourier law. -/
theorem Closed.symmetry (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    (ha : agrees f) (ht : t ∈ Icc 0 T) :
    OddOdd (θ t) ∧ agrees (θ t) ∧ u t 0 = 0 := by
  refine ⟨(h.parity hu hf ht).1, ?_, h.stagnation hu hf ht⟩
  intro z
  by_cases hz : θ t z = 0
  · rw [hz, mul_zero]
  · exact (h.strict_sign hu hf ha ht hz).le

/-- The signed accumulation inequality now requires a sign hypothesis
only on the initial datum. -/
theorem Closed.odd_multiscale (h : Closed single f T θ u) (hu : Unique single)
    (hf : OddOdd f) (ha : agrees f) (ht : t ∈ Icc 0 T) (n : ℕ) :
    gain * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content (θ t) j) ≤
      -(fderiv ℝ (u t) 0 (1, 0)).1 :=
  h.multiscale ht (h.symmetry hu hf ha ht).2.1 n

/-! ### Smoothness forces small square averages near the axes -/

/-- The rectangular mixed difference of a smooth odd-odd scalar is the
scalar itself. This gives the product of the two distances to the axes. -/
theorem OddOdd.quadratic (hf : OddOdd f) (hd : ContDiff ℝ ∞ f) {B : ℝ}
    (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B) (z : Point) :
    |f z| ≤ B * |z.2| * |z.1| := by
  let a : Point := (0, z.2)
  let F := fun x => f x - f (x - a)
  let D := fderiv ℝ f
  have hd' := hd.differentiable (by simp)
  have hm (x : Point) : HasFDerivAt F (D x - D (x - a)) x := by
    have hg := ((hd' (x - a)).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
    rw [ContinuousLinearMap.comp_id] at hg
    exact (hd' x).hasFDerivAt.fun_sub hg
  obtain ⟨p, _, hp⟩ := domain_mvt (fun x _ => (hm x).hasFDerivWithinAt)
    (convex_univ : Convex ℝ (univ : Set Point)) (mem_univ a) (mem_univ z)
  have hD : Differentiable ℝ D := (hd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hB (x : Point) : ‖fderiv ℝ D x‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one, show D = fderiv ℝ f from rfl, norm_iteratedFDeriv_fderiv]
    exact hb x
  have hle := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hD x) (fun x _ => hB x) (mem_univ (p - a)) (mem_univ p)
  have h0 : f 0 = 0 := hf.vanish (by simp)
  have ha : f a = 0 := hf.vanish (by simp [a])
  have hz : f (z - a) = 0 := hf.vanish (by simp [a])
  change f z - f (z - a) - (f a - f (a - a)) = _ at hp
  rw [hz, ha, sub_self, h0, sub_zero, sub_zero, sub_zero] at hp
  rw [hp, ← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [sub_sub_cancel] at hle
  have he : ‖a‖ = |z.2| := by simp [a, Prod.norm_def]
  have he' : ‖z - a‖ = |z.1| := by simp [a, Prod.norm_def]
  rw [he] at hle
  rw [← he']
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem content_bound (hr : Rapid f) {j : ℕ} {A : ℝ}
    (hb : ∀ z ∈ square j, |f z| ≤ A) : |content f j| ≤ A := by
  have hw := width_pos j
  have hi := (show |∫ z in square j, f z| ≤ ∫ z in square j, |f z|
    from abs_integral_le_integral_abs).trans
    (setIntegral_mono_on (hr.integrable.abs.integrableOn)
      (integrableOn_const (box_finite _ _)) (box_meas _ _) hb)
  rw [setIntegral_const, smul_eq_mul, square, box_area hw hw, ← pow_two, mul_comm] at hi
  rw [content, abs_div, abs_of_pos (pow_pos hw _), div_le_iff₀ (pow_pos hw _)]
  exact hi

/-- One constant works for all scales and all times on the closed slab. -/
theorem Closed.square_decay (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 T, ∀ j, |content (θ t) j| ≤ B * width j ^ 2 := by
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 0 2
  let A := max C 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨4 * A, by positivity, fun s hs j => ?_⟩
  have hb (z : Point) : ‖iteratedFDeriv ℝ 2 (θ s) z‖ ≤ A := by
    apply le_trans _ (le_max_left C 1)
    simpa only [pow_zero, one_mul] using hC s hs z
  apply content_bound (h.rapid_at hs)
  intro z hz
  have hw := width_pos j
  apply ((h.parity hu hf hs).1.quadratic (h.rapid_at hs).1 hb z).trans
  rw [abs_of_pos (hw.trans hz.2.1), abs_of_pos (hw.trans hz.1.1)]
  calc
    _ ≤ A * (2 * width j) * (2 * width j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz.2.2.le hA.le)
        hz.1.2.le (hw.trans hz.1.1).le (by positivity)
    _ = _ := by ring

private theorem width_limit : Tendsto width atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

/-- A smooth closed slab cannot contain uniformly positive averages at
arbitrarily fine scales, even with a different observation time at every scale. -/
theorem Closed.fine_squares (h : Closed m f T θ u) (hu : Unique m) (hf : OddOdd f)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T, |content (θ t) j| < a := by
  obtain ⟨B, _, hb⟩ := h.square_decay hu hf
  have hlim := (width_limit.pow 2).const_mul B
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const ha] with j hj t ht
  exact (hb t ht j).trans_lt hj

/-- A scale-sensitive sufficient condition. The magnitudes of the averages
are allowed to tend to zero. The data and solution are fixed throughout. -/
theorem breakdown_of_square_ratio (hu : Unique m) (hf : Rapid f) (ho : OddOdd f)
    (hT : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hc : ∀ M : ℝ, 0 < M → ∃ t ∈ Ioo 0 T, ∃ j,
      M * width j < |content (θ t) j|) : Breakdown m := by
  apply breakdown_of_gradient hu hf hT hs
  intro M
  let B := max M 1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨s, hst, j, hj⟩ := hc (2 * B) (by positivity)
  refine ⟨s, hst, ?_⟩
  by_contra! hn
  have ht : s ∈ Icc 0 s := ⟨hst.1.le, le_rfl⟩
  have hrapid := (hs s hst).rapid_at ht
  have hodd := ((hs s hst).parity hu ho ht).1
  apply hj.not_ge
  apply content_bound hrapid
  intro z hz
  let p : Point := (0, z.2)
  have he := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hrapid.1.differentiable (by simp) y)
    (fun y _ => (hn y).trans (le_max_left M 1)) (mem_univ p) (mem_univ z)
  have hw := width_pos j
  have hd : ‖z - p‖ = |z.1| := by simp [p, Prod.norm_def]
  rw [hodd.vanish (z := p) (by simp [p]), sub_zero, Real.norm_eq_abs,
    hd, abs_of_pos (hw.trans hz.1.1)] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hz.1.2.le hb.le).trans_eq (by dsimp [B]; ring))

/-- In particular a fixed positive lower bound at arbitrarily fine scales
forces breakdown. This implication does not assert dynamical supply. -/
theorem breakdown_of_square_supply (hu : Unique m) (hf : Rapid f) (ho : OddOdd f)
    (hT : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u) {a : ℝ} (ha : 0 < a)
    (hc : ∀ n : ℕ, ∃ j ≥ n, ∃ t ∈ Ioo 0 T, a ≤ |content (θ t) j|) : Breakdown m := by
  apply breakdown_of_square_ratio hu hf ho hT hs
  intro M _
  have hl := width_limit.const_mul M
  rw [mul_zero] at hl
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hl.eventually_lt_const ha)
  obtain ⟨j, hj, s, hst, hs'⟩ := hc n
  exact ⟨s, hst, j, (hn j hj).trans_le hs'⟩

private theorem width_moment (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * width j) ≤ 2 := by
  have hid (k : ℕ) :
      (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * width j) =
        2 - ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, width, pow_succ]
      push_cast
      ring
  rw [hid]
  exact sub_le_self _ (by positivity)

/-- Unbounded accumulated signed content, with time and truncation both
free to vary on one fixed solution, forces breakdown. -/
theorem breakdown_of_accumulation (hu : Unique m) (hf : Rapid f) (ho : OddOdd f)
    (hT : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hc : ∀ A : ℝ, 0 < A → ∃ t ∈ Ioo 0 T, ∃ n : ℕ,
      A < ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content (θ t) j) : Breakdown m := by
  apply breakdown_of_square_ratio hu hf ho hT hs
  intro M hM
  obtain ⟨s, hst, n, hn⟩ := hc (M * 2) (by positivity)
  refine ⟨s, hst, ?_⟩
  by_contra! h
  apply hn.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_left (width_moment n) hM.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm M]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h j)) (by positivity)

end LogEuler.Plane
