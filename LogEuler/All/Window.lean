/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Powers
public import LogEuler.Translation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! A spatial modulus of the velocity gradient from the scalar slope alone. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff Topology NNReal
namespace LogEuler.Plane

/-- Equicontinuity of horizontal compression at the origin for the full
class of rapid data with a common gradient bound. -/
def UniformStrain (m : ℝ → ℝ) : Prop :=
  ∀ B d : ℝ, 1 ≤ B → 0 < d → ∃ R : ℝ, 0 < R ∧
    ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
      (∀ z, ‖fderiv ℝ f z‖ ≤ B) → ∀ x : Point, ‖x‖ ≤ R →
        |-(fderiv ℝ u x (1, 0)).1 - (-(fderiv ℝ u 0 (1, 0)).1)| ≤ d

variable {f g : Field} {u v : Point → Point} {m P : ℝ → ℝ}

theorem Rapid.sub (hf : Rapid f) (hg : Rapid g) : Rapid (f - g) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  intro a b
  obtain ⟨C,hC⟩ := hf.2 a b
  obtain ⟨D,hD⟩ := hg.2 a b
  refine ⟨C+D, fun x => ?_⟩
  rw [iteratedFDeriv_sub_apply (hf.1.contDiffAt.of_le (by simp)) (hg.1.contDiffAt.of_le (by simp))]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ (1+‖x‖)^a)).trans ?_
  rw [mul_add]
  exact add_le_add (hC x) (hD x)

/-- Subtraction preserves both Fourier integrability clauses and the
velocity identity, with no symbol growth assumptions. -/
theorem Velocity.sub (hu : Velocity m f u) (hv : Velocity m g v) :
    Velocity m (f - g) (u - v) := by
  have hc (k : Point) : (fun x => (f - g) x * cos (dot k x)) =
      fun x => f x * cos (dot k x) - g x * cos (dot k x) :=
    funext fun x => sub_mul _ _ _
  have hs (k : Point) : (fun x => -((f - g) x * sin (dot k x))) =
      fun x => -(f x * sin (dot k x)) - -(g x * sin (dot k x)) := by
    funext x
    rw [Pi.sub_apply]
    ring
  have ht (k : Point) : transform (f-g) k = transform f k - transform g k := by
    unfold transform
    rw [hc, hs, integral_sub (hu.2.1 k).1 (hv.2.1 k).1,
      integral_sub (hu.2.1 k).2 (hv.2.1 k).2]
    rfl
  have hw (x : Point) : wave m (f-g) x = fun k => wave m f x k - wave m g x k := by
    funext k
    simp only [wave, ht, Prod.fst_sub, Prod.snd_sub]
    rw [← sub_smul]
    congr 1
    ring
  refine ⟨hu.1.sub hv.1, ?_, ?_⟩
  · intro k
    rw [hc, hs]
    exact ⟨(hu.2.1 k).1.sub (hv.2.1 k).1, (hu.2.1 k).2.sub (hv.2.1 k).2⟩
  intro x
  obtain ⟨hi,he⟩ := hu.2.2 x
  obtain ⟨hj,hd⟩ := hv.2.2 x
  rw [hw]
  refine ⟨hi.sub hj, ?_⟩
  rw [Pi.sub_apply, he, hd, integral_sub hi hj, smul_sub]

/-- The full gradient has a modulus uniform in the two spatial base points.
There is no prescribed amplitude bound on the scalar. Subtracting two
translates produces a new datum of amplitude at most `B * R`. -/
theorem LipEstimate.gradient_window (he : LipEstimate m P) (hm : SymbolBound m)
    (hp : ∀ L : ℝ, 1 ≤ L → 0 ≤ P L) :
    ∃ C : ℝ, 0 < C ∧ ∀ B R : ℝ, 0 < B → 0 < R → R ≤ 2 →
      ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f →
      (∀ z, ‖fderiv ℝ f z‖ ≤ B) → ∀ x y : Point, ‖x-y‖ ≤ R →
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * (B*R) * P (1 + log (2/R)) := by
  obtain ⟨C,hC,hle⟩ := he
  refine ⟨C,hC,?_⟩
  intro B R hB hR hR' f u hv hf hb x y hxy
  have hdiff := (hv.translate hf x).sub (hv.translate hf y)
  have hrapid := (hf.translate x).sub (hf.translate y)
  have hM : 1 ≤ 2/R := (le_div_iff₀ hR).mpr (by simpa)
  have hval (z : Point) : |f (x+z) - f (y+z)| ≤ B * R := by
    have h := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hb z)
      (mem_univ (y+z)) (mem_univ (x+z))
    rw [Real.norm_eq_abs, add_sub_add_right_eq_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxy hB.le)
  have ht (w : Point) := (hf.translate w).1.differentiable (by simp)
  have hderiv (z : Point) :
      ‖fderiv ℝ ((fun a => f (x+a)) - (fun a => f (y+a))) z‖ ≤ B * R * (2/R) := by
    rw [fderiv_sub (ht x z) (ht y z), fderiv_comp_add_left, fderiv_comp_add_left]
    exact (norm_sub_le_of_le (hb _) (hb _)).trans_eq (by field_simp; ring)
  have hP := hp _ (le_add_of_nonneg_right (log_nonneg hM))
  have hLip : LipschitzWith ⟨C * (B*R) * P (1 + log (2/R)), by positivity⟩
      ((fun z => u (x+z)) - (fun z => u (y+z))) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    exact hle hdiff hrapid (B*R) (2/R) (by positivity) hM hval hderiv a b
  have hu (w : Point) := ((hv.translate hf w).smooth_of_bound hm (hf.translate w).moments).differentiable
    (by simp)
  have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := 0) hLip
  rw [fderiv_sub (hu x 0) (hu y 0), fderiv_comp_add_left, fderiv_comp_add_left,
    add_zero, add_zero] at h
  exact h

private theorem small_radius (K p : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 2 ∧ K * R * (1 + log (2/R))^(1+p) ≤ d := by
  have ht : Tendsto (fun L : ℝ => 2 * K * exp 1 * (L^(1+p) * exp (-L))) atTop (𝓝 0) := by
    simpa only [neg_one_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+p) 1 zero_lt_one).const_mul
        (2 * K * exp 1)
  obtain ⟨L,hL,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (gt_mem_nhds hd))).exists
  let R := 2 / exp (L-1)
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ 2 := div_le_self (by norm_num) (one_le_exp_iff.mpr (by linarith))
  refine ⟨R,hR,hR',?_⟩
  have he : 2 / R = exp (L-1) := by unfold R; field_simp
  rw [he, log_exp, show 1 + (L-1) = L by ring]
  calc
    _ = 2 * K * exp 1 * (L^(1+p) * exp (-L)) := by
      unfold R
      rw [exp_sub, exp_neg, div_eq_mul_inv 2, inv_div]
      ring
    _ ≤ _ := le_of_lt hl

private theorem compression_diff_le (u : Point → Point) (x y : Point) :
    |-(fderiv ℝ u x (1, 0)).1 - (-(fderiv ℝ u y (1, 0)).1)| ≤
      ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
  rw [← neg_sub', abs_neg, ← Real.norm_eq_abs]
  let A := fderiv ℝ u x - fderiv ℝ u y
  change ‖(A (1,0)).1‖ ≤ ‖A‖
  exact (norm_fst_le _).trans ((A.le_opNorm (1,0)).trans_eq (by simp [Prod.norm_def]))

/-- Any polynomial growth on the logarithmic scale gives the requested
uniform strain bound, with no dependence of the radius on higher derivatives. -/
theorem LipEstimate.uniform_strain (he : LipEstimate m P) (hm : SymbolBound m)
    {p : ℝ} (hP : ∀ L : ℝ, 1 ≤ L → 0 ≤ P L ∧ P L ≤ L^(1+p)) :
    UniformStrain m := by
  obtain ⟨C,hC,hg⟩ := he.gradient_window hm (fun L hL => (hP L hL).1)
  intro B d hB hd
  have hB' := zero_lt_one.trans_le hB
  obtain ⟨R,hR,hR',heR⟩ := small_radius (C * B) p hd
  refine ⟨R,hR,?_⟩
  intro f u hv hf hb x hx
  have hM : 1 ≤ 2/R := (le_div_iff₀ hR).mpr (by simpa)
  have hL : 1 ≤ 1 + log (2/R) := le_add_of_nonneg_right (log_nonneg hM)
  calc
    _ ≤ ‖fderiv ℝ u x - fderiv ℝ u 0‖ := compression_diff_le _ _ _
    _ ≤ C * (B*R) * P (1 + log (2/R)) :=
      hg B R hB' hR hR' hv hf hb x 0 (by simpa)
    _ ≤ C * (B*R) * (1 + log (2/R))^(1+p) :=
      mul_le_mul_of_nonneg_left (hP _ hL).2 (by positivity)
    _ ≤ d := by rwa [← mul_assoc C B R]

theorem log_uniform_strain {p : ℝ} (hp : 0 < p) : UniformStrain (logPower p) := by
  apply (logPower_estimate hp).uniform_strain (SymbolBound.logPower_bound hp.le) (p := p)
  intro L hL
  exact ⟨rpow_nonneg (zero_le_one.trans hL) _, le_rfl⟩

theorem double_uniform_strain {p : ℝ} (hp : 0 < p) : UniformStrain (doublePower p) := by
  apply (doublePower_estimate hp).uniform_strain (SymbolBound.doublePower_bound hp.le) (p := p)
  intro L hL
  have hL' := zero_lt_one.trans_le hL
  have hlog := log_nonneg hL
  unfold Higher.doubleLevel
  refine ⟨by positivity, ?_⟩
  rw [rpow_add hL', rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (by linarith [log_le_sub_one_of_pos hL']) hp.le) hL'.le

end LogEuler.Plane
