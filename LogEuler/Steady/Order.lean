/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Reflection
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Monotone iteration in the first quadrant and convergence of the heat mixture. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Steady
namespace Iteration

private theorem sigmoid_mono : Monotone sigmoid :=
  fun _ _ h => sub_le_sub (smoothTransition.monotone h)
    (smoothTransition.monotone (neg_le_neg h))

private theorem sigmoid_odd (x : ℝ) : sigmoid (-x) = -sigmoid x := by
  rw [sigmoid, sigmoid, neg_neg, neg_sub]

private theorem sigmoid_cts : Continuous sigmoid :=
  smoothTransition.continuous.sub (smoothTransition.continuous.comp continuous_neg)

private theorem sigmoid_abs (x : ℝ) : |sigmoid x| ≤ 1 := by
  unfold sigmoid
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _),
     (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)⟩

private theorem sigmoid_plateau {x : ℝ} (hx : 1 ≤ x) : sigmoid x = 1 := by
  rw [sigmoid, smoothTransition.one_of_one_le hx,
    smoothTransition.zero_of_nonpos (neg_nonpos.mpr (zero_le_one.trans hx)), sub_zero]

private def seed : Field := fun z => Real.sign (z.1 * z.2)

private theorem seed_eq (z : Point) (hz : z ∈ quadrant) : seed z = 1 :=
  Real.sign_of_pos (mul_pos hz.1 hz.2)

private theorem seed_profile : Profile seed := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · unfold seed Real.sign
    exact Measurable.ite (measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const)
      measurable_const (Measurable.ite
        (measurableSet_lt measurable_const (measurable_fst.mul measurable_snd))
        measurable_const measurable_const)
  · intro z
    unfold seed
    rcases Real.sign_apply_eq (z.1*z.2) with h | h | h <;> simp [h]
  · intro x y
    simp only [seed, neg_mul, mul_neg, Real.sign_neg, and_self]
  · exact fun z hz => zero_le_one.trans_eq (seed_eq z hz).symm
  · exact fun z hx hy => seed_eq z ⟨zero_lt_one.trans_le hx, zero_lt_one.trans_le hy⟩

private theorem seed_max {g : Field} (hg : Profile g) (z : Point) (hz : z ∈ quadrant) :
    g z ≤ seed z :=
  (le_abs_self _).trans ((hg.1.2 z).trans_eq (seed_eq z hz).symm)

variable {u : ℕ → Field} {g : Field}

/-- A decreasing sequence in the open first quadrant has a full pointwise
limit. The two axes are fixed by oddness. -/
private theorem full_limit (hu : ∀ n, Profile (u n))
    (hd : ∀ n, ∀ z ∈ quadrant, u (n+1) z ≤ u n z) :
    ∃ g : Field, ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (g z)) := by
  let P := fun z : Point => ∃ a : ℝ, Tendsto (fun n => u n z) atTop (𝓝 a)
  have hflip {z : Point} (b : Bool) (h : P (axisFlip b z)) : P z := by
    obtain ⟨a,ha⟩ := h
    exact ⟨-a,ha.neg.congr' (Eventually.of_forall fun n =>
      congrFun ((hu n).2.1.reflect_eq b) z)⟩
  have hq (z : Point) (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) : P z := by
    rcases (mul_nonneg hx hy).eq_or_lt with he | hp
    · exact ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        ((hu n).2.1.vanish he.symm).symm)⟩
    have hz : z ∈ quadrant := ⟨pos_of_mul_pos_left hp hy,pos_of_mul_pos_right hp hx⟩
    refine ⟨_,tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun n => hd n z hz)) ?_⟩
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hu n).2.2.1 z hz
  have hr (z : Point) (hx : 0 ≤ z.1) : P z := by
    rcases le_total 0 z.2 with hy | hy
    · exact hq z hx hy
    · exact hflip false (hq _ hx (neg_nonneg.mpr hy))
  have hall (z : Point) : P z := by
    rcases le_total 0 z.1 with hx | hx
    · exact hr z hx
    · exact hflip true (hr _ (neg_nonneg.mpr hx))
  exact ⟨fun z => (hall z).choose, fun z => (hall z).choose_spec⟩

private theorem profile_limit (hu : ∀ n, Profile (u n))
    (hl : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (g z))) : Profile g := by
  refine ⟨⟨measurable_of_tendsto_metrizable (fun n => (hu n).1.1)
    (tendsto_pi_nhds.mpr hl), fun z =>
      le_of_tendsto (hl z).abs (Eventually.of_forall fun n => (hu n).1.2 z)⟩,?_,?_,?_⟩
  · intro x y
    exact ⟨tendsto_nhds_unique (hl (-x,y)) ((hl (x,y)).neg.congr'
        (Eventually.of_forall fun n => ((hu n).2.1 x y).1.symm)),
      tendsto_nhds_unique (hl (x,-y)) ((hl (x,y)).neg.congr'
        (Eventually.of_forall fun n => ((hu n).2.1 x y).2.symm))⟩
  · exact fun z hz => ge_of_tendsto (hl z) (Eventually.of_forall fun n => (hu n).2.2.1 z hz)
  · exact fun z hx hy => tendsto_nhds_unique (hl z) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((hu n).2.2.2 z hx hy).symm))

private theorem stream_meas {g : Field} (hg : Bdd g) : Measurable (stream g) := by
  have hpair : Measurable (fun p : Point × Point => (p.2.1*p.2.2,p.1)) := by fun_prop
  have hw := (warm_measurable hg).comp hpair
  simp only [Function.comp_def] at hw
  have hm : Measurable (fun p : Point × Point => exp (-p.2.2) * warm (p.2.1*p.2.2) g p.1) :=
    (by fun_prop : Measurable (fun p : Point × Point => exp (-p.2.2))).mul hw
  have hh := (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict mixDomain)).measurable
  exact hh

private theorem warm_limit (hu : ∀ n, Profile (u n))
    (hl : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (g z))) {h : ℝ} (hh : 0 < h)
    (x : Point) : Tendsto (fun n => warm h (u n) x) atTop (𝓝 (warm h g x)) := by
  have hone : Bdd (fun _ => 1) := ⟨measurable_const, fun _ => by simp⟩
  have hi : Integrable (fun y => green h (x-y)) := by
    simpa only [one_mul] using warm_integrable hone hh x
  unfold warm
  refine tendsto_integral_of_dominated_convergence (fun y => ‖green h (x-y)‖)
    (fun n => (warm_integrable (hu n).1 hh x).aestronglyMeasurable) hi.norm ?_
    (Eventually.of_forall fun y => (hl y).mul_const _)
  intro n
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs (u n y)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((hu n).1.2 y)

private theorem stream_limit (hu : ∀ n, Profile (u n))
    (hl : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (g z))) (x : Point) :
    Tendsto (fun n => stream (u n) x) atTop (𝓝 (stream g x)) := by
  unfold stream
  refine tendsto_integral_of_dominated_convergence (fun p => exp (-p.2))
    (fun n => (stream_integrable (hu n).1 x).integrable.aestronglyMeasurable)
    mix_integrable.integrable ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (warm_abs (hu n).1 (mul_pos hp.1.1 hp.2) x)
  · filter_upwards [ae_restrict_mem measurableSet_mixDomain] with p hp
    exact (warm_limit hu hl (mul_pos hp.1.1 hp.2) x).const_mul _

variable {r ε : ℝ}

private theorem update_mono {f : Field} (hf : Profile f) (hg : Profile g) (he : 0 < ε)
    (h : ∀ z ∈ quadrant, f z ≤ g z) : ∀ z ∈ quadrant, Update ε f z ≤ Update ε g z :=
  fun z hz => sigmoid_mono (div_le_div_of_nonneg_right
    (stream_mono hf.1 hg.1 hf.2.1 hg.2.1 h z hz) he.le)

private theorem update_profile (hg : Profile g) (he : 0 < ε) (hr : r ≤ 1)
    (hs : ∀ z : Point, r ≤ z.1 → r ≤ z.2 → ε ≤ stream g z) : Profile (Update ε g) := by
  refine ⟨⟨sigmoid_cts.measurable.comp ((stream_meas hg.1).div_const ε),
    fun _ => sigmoid_abs _⟩,?_,?_,?_⟩
  · intro x y
    obtain ⟨h₁,h₂⟩ := stream_odd hg.1 hg.2.1 x y
    simp only [Update, h₁, h₂, neg_div, sigmoid_odd, and_self]
  · intro z hz
    have hb : Bdd (fun _ => 0) := ⟨measurable_const,fun _ => by simp⟩
    have ho : OddOdd (fun _ => 0) := by intro x y; simp
    have hn : 0 ≤ stream g z := by
      simpa only [stream,warm,zero_mul,integral_zero,mul_zero] using
        stream_mono hb hg.1 ho hg.2.1 hg.2.2.1 z hz
    have hs₀ : sigmoid 0 = 0 := by simp [sigmoid]
    exact hs₀.symm.trans_le (sigmoid_mono (div_nonneg hn he.le))
  · exact fun z hx hy => sigmoid_plateau ((one_le_div he).mpr
      (hs z (hr.trans hx) (hr.trans hy)))

end Iteration
open Iteration

/-- The selected fixed profile dominates every profile lying below its own
update in the first quadrant. The lower bound is needed only on the plateau. -/
theorem maximal_fixed_profile {ε r : ℝ} (he : 0 < ε) (hr : r ∈ Ioc (0:ℝ) 1)
    (hl : ∀ {f : Field}, Profile f → ∀ z : Point, r ≤ z.1 → r ≤ z.2 → ε ≤ stream f z) :
    ∃ g : Field, Profile g ∧ g = Update ε g ∧
      (∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1) ∧
      ∀ {f : Field}, Profile f → (∀ z ∈ quadrant, f z ≤ Update ε f z) →
        ∀ z ∈ quadrant, f z ≤ g z := by
  let u : ℕ → Field := fun n => (Update ε)^[n] seed
  have hs (n : ℕ) : u (n+1) = Update ε (u n) := Function.iterate_succ_apply' _ _ _
  have hu (n : ℕ) : Profile (u n) := by
    induction n with
    | zero => exact seed_profile
    | succ n ih =>
      rw [hs]
      exact update_profile ih he hr.2 (hl ih)
  have hd (n : ℕ) : ∀ z ∈ quadrant, u (n+1) z ≤ u n z := by
    induction n with
    | zero => exact seed_max (hu 1)
    | succ n ih =>
      simpa only [← hs] using update_mono (hu (n+1)) (hu n) he ih
  obtain ⟨g,hg⟩ := full_limit hu hd
  have hp := profile_limit hu hg
  have hfix : g = Update ε g := by
    funext z
    have hnext : Tendsto (fun n => Update ε (u n) z) atTop (𝓝 (Update ε g z)) :=
      (sigmoid_cts.tendsto _).comp ((stream_limit hu hg z).div_const ε)
    exact tendsto_nhds_unique ((hg z).comp (tendsto_add_atTop_nat 1))
      (hnext.congr' (Eventually.of_forall fun n => congrFun (hs n).symm z))
  refine ⟨g,hp,hfix,?_,?_⟩
  · intro z hx hy
    exact (congrFun hfix z).trans (sigmoid_plateau ((one_le_div he).mpr (hl hp z hx hy)))
  intro f hf hsub
  have hb (n : ℕ) : ∀ z ∈ quadrant, f z ≤ u n z := by
    induction n with
    | zero => exact seed_max hf
    | succ n ih =>
      rw [hs]
      exact fun z hz => (hsub z hz).trans (update_mono hf (hu n) he ih z hz)
  exact fun z hz => ge_of_tendsto (hg z) (Eventually.of_forall fun n => hb n z hz)

/-- One constant works for all plateau radii down to arbitrarily small scales. -/
theorem fixed_of_lower (hl : GreenLower) : ∃ b : ℝ, 0 < b ∧ ∀ r ∈ Ioc (0:ℝ) 1,
    ∃ g : Field, Profile g ∧ g = Update (b*r^2) g ∧
      ∀ z : Point, r ≤ z.1 → r ≤ z.2 → g z = 1 := by
  obtain ⟨b,hb,h⟩ := hl
  refine ⟨b,hb,?_⟩
  intro r hr
  obtain ⟨g,hp,hg,hs,_⟩ := maximal_fixed_profile (mul_pos hb (pow_pos hr.1 2)) hr
    (fun hf => h hf r hr)
  exact ⟨g,hp,hg,hs⟩

end LogEuler.Plane.Steady
