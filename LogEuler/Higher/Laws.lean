/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Higher.Core
public import LogEuler.Laplace.Laws

/-!
# Positive heat representations of arbitrary logarithmic powers

Multiplication of Laplace transforms corresponds to addition of two positive
heat times. The extra powers of squared frequency are transferred to the
heat integrand by a change of measure on the open ray. A comparison at
low frequency also proves optimality of the resulting polynomial order.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology
namespace LogEuler.Plane.Higher

/-- Push the product measure forward by addition. The product of the two
exponentials is integrable even when the two measures have infinite mass. -/
theorem product_laplace {F G : ℝ → ℝ} {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (hf : LaplaceLaw μ F) (hg : LaplaceLaw ν G) :
    ∃ σ : Measure ℝ, SFinite σ ∧ (∀ᵐ t ∂σ, 0 < t) ∧
      LaplaceLaw σ (fun q => F q * G q) := by
  let T := fun z : ℝ × ℝ => z.1 + z.2
  have hT : Measurable T := measurable_fst.add measurable_snd
  refine ⟨(μ.prod ν).map T, inferInstance, ?_, ?_⟩
  · rw [ae_map_iff hT.aemeasurable measurableSet_Ioi]
    apply (Measure.ae_prod_iff_ae_ae (p := fun z => 0 < T z) (hT measurableSet_Ioi)).mpr
    exact hμ.mono fun _ ht => hν.mono fun _ hu => add_pos ht hu
  intro q hq
  obtain ⟨hi, he⟩ := hf q hq
  obtain ⟨hj, hd⟩ := hg q hq
  let g := fun t : ℝ => exp (-(t*q))
  have hm : Measurable g := by unfold g; fun_prop
  have hmul : g ∘ T = fun z => g z.1 * g z.2 := by
    funext z
    simp only [Function.comp_apply, T, g, add_mul, neg_add, exp_add]
  have hprod : Integrable (g ∘ T) (μ.prod ν) := by
    rw [hmul]
    exact hi.mul_prod hj
  change Integrable g ((μ.prod ν).map T) ∧ (∫ t, g t ∂(μ.prod ν).map T) = F q * G q
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable).mpr hprod, ?_⟩
  rw [integral_map hT.aemeasurable hm.aestronglyMeasurable]
  change (∫ z, (g ∘ T) z ∂μ.prod ν) = F q * G q
  rw [hmul, integral_prod_mul]
  exact congrArg₂ (· * ·) he hd

/-- A density of `t⁻ⁿ` turns the Laplace transform of `m(√q)/q^(n+1)`
into a law of order `n`. Positivity of the heat time permits cancellation
on a set of full measure. -/
theorem law_of_laplace {m : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} [SFinite μ]
    (hμ : ∀ᵐ t ∂μ, 0 < t) (hf : LaplaceLaw μ (fun q => m (√q) / q^(n+1))) :
    ∃ σ : Measure ℝ, SFinite σ ∧ Law n m σ := by
  let w := fun t : ℝ => ENNReal.ofReal ((t^n)⁻¹)
  have hw : Measurable w := by unfold w; fun_prop
  have hw' : ∀ᵐ t ∂μ, w t < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨μ.withDensity w, inferInstance, ?_, ?_⟩
  · exact (ae_withDensity_iff hw).mpr (hμ.mono fun _ ht _ => ht)
  intro q hq
  obtain ⟨hi, he⟩ := hf q hq
  have heq : (fun t => (w t).toReal • ((t*q)^n * exp (-(t*q)))) =ᵐ[μ]
      fun t => q^n * exp (-(t*q)) := by
    filter_upwards [hμ] with t ht
    dsimp only [w]
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_pow]
    field_simp
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hw hw']
    exact (hi.const_mul (q^n)).congr heq.symm
  · rw [integral_withDensity_eq_integral_toReal_smul hw hw', integral_congr_ae heq,
      integral_const_mul, he]
    dsimp only
    rw [pow_succ]
    field_simp

private theorem shifted_laplace {g : ℝ → ℝ} (hg : ∀ q : ℝ, 0 < q → 0 < g (√q))
    (hbase : ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ μ : Measure ℝ, SFinite μ ∧
      HeatLaw (fun r => g r ^ a) μ)
    (n : ℕ) {p : ℝ} (hp : (n : ℝ) < p) (hp' : p ≤ (n : ℝ) + 1) :
    ∃ μ : Measure ℝ, SFinite μ ∧ (∀ᵐ t ∂μ, 0 < t) ∧
      LaplaceLaw μ (fun q => g (√q) ^ p / q^(n+1)) := by
  induction n generalizing p with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hp hp'
    obtain ⟨μ, hm, hpos, hl⟩ := hbase p hp hp'
    refine ⟨μ, hm, hpos, ?_⟩
    simpa only [zero_add, pow_one] using hl
  | succ n ih =>
    rw [Nat.cast_succ] at hp hp'
    obtain ⟨μ, _, hμ, hf⟩ := ih (p := p-1) (by linarith) (by linarith)
    obtain ⟨ν, _, hν, hh⟩ := hbase 1 zero_lt_one le_rfl
    obtain ⟨σ, hσ, hpos, hl⟩ := product_laplace hμ hν hf hh
    refine ⟨σ, hσ, hpos, ?_⟩
    intro q hq
    obtain ⟨hi, he⟩ := hl q hq
    refine ⟨hi, he.trans ?_⟩
    dsimp only
    rw [div_mul_div_comm, ← rpow_add (hg q hq), sub_add_cancel, ← pow_succ]

/-- The exponent determines the polynomial order. The initial positive
fractional power is in the half-open interval `(0,1]`, including when the
requested exponent is an integer. -/
theorem power_law_of_fractional {g : ℝ → ℝ} (hg : ∀ q : ℝ, 0 < q → 0 < g (√q))
    (hbase : ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ μ : Measure ℝ, SFinite μ ∧
      HeatLaw (fun r => g r ^ a) μ) {p : ℝ} (hp : 0 < p) :
    ∃ μ : Measure ℝ, SFinite μ ∧ Law (⌈p⌉₊ - 1) (fun r => g r ^ p) μ := by
  have hceil := Nat.ceil_pos.mpr hp
  have hn := (Nat.ceil_eq_iff hceil.ne').mp (rfl : ⌈p⌉₊ = ⌈p⌉₊)
  have hn' : p ≤ ((⌈p⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_pred hceil, sub_add_cancel]
    exact hn.2
  obtain ⟨μ, _, hμ, hf⟩ := shifted_laplace hg hbase (⌈p⌉₊ - 1) hn.1 hn'
  exact law_of_laplace (m := fun r => g r ^ p) hμ hf

private theorem single_sqrt_pos (q : ℝ) (hq : 0 < q) : 0 < single (√q) := by
  unfold single
  rw [sq_sqrt hq.le]
  exact log_pos (lt_add_of_pos_right 1 hq)

theorem log_law_ceil {p : ℝ} (hp : 0 < p) :
    ∃ μ : Measure ℝ, SFinite μ ∧ Law (⌈p⌉₊ - 1) (logPower p) μ :=
  power_law_of_fractional single_sqrt_pos (fun _ ha ha' => logPower_law ha ha') hp

theorem double_law_ceil {p : ℝ} (hp : 0 < p) :
    ∃ μ : Measure ℝ, SFinite μ ∧ Law (⌈p⌉₊ - 1) (doublePower p) μ :=
  power_law_of_fractional (g := fun r => log (1 + single r))
    (fun q hq => log_pos (lt_add_of_pos_right 1 (single_sqrt_pos q hq)))
    (fun _ ha ha' => doublePower_law ha ha') hp

theorem log_law {p : ℝ} (hp : 0 < p) :
    ∃ (n : ℕ) (μ : Measure ℝ), SFinite μ ∧ Law n (logPower p) μ :=
  ⟨⌈p⌉₊ - 1, log_law_ceil hp⟩

theorem double_law {p : ℝ} (hp : 0 < p) :
    ∃ (n : ℕ) (μ : Measure ℝ), SFinite μ ∧ Law n (doublePower p) μ :=
  ⟨⌈p⌉₊ - 1, double_law_ceil hp⟩

/-- If the multiplier vanishes at low frequency at least as fast as `q^p`
and is positive at one, any positive law must compensate at least `p-1`
powers of `q`. This follows by comparing the kernels at `q` and at one. -/
theorem Law.order_bound {m : ℝ → ℝ} {μ : Measure ℝ} {n : ℕ} (h : Law n m μ)
    {p : ℝ} (hm : 0 < m 1) (hsmall : ∀ q ∈ Ioc (0:ℝ) 1, m (√q) ≤ q^p) :
    p ≤ (n : ℝ) + 1 := by
  by_contra! hlt
  have hr : 0 < p - ((n : ℝ) + 1) := sub_pos.mpr hlt
  have ht : Tendsto (fun q : ℝ => q^(p-((n:ℝ)+1))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ => q^(p-((n:ℝ)+1))) 0 :=
      continuousAt_id.rpow_const (Or.inr hr.le)
    have hu : Tendsto (fun q : ℝ => q^(p-((n:ℝ)+1))) (𝓝[>] (0:ℝ))
        (𝓝 ((0:ℝ)^(p-((n:ℝ)+1)))) := hc.continuousWithinAt
    rwa [zero_rpow hr.ne'] at hu
  obtain ⟨hi, he⟩ := h.2 1 zero_lt_one
  refine hm.not_ge (ge_of_tendsto ht ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with q hq
  have hq0 : 0 < q := hq.1
  obtain ⟨hj, hd⟩ := h.2 q hq0
  have hcomp := integral_mono_ae (hi.const_mul (q^n)) hj (by
    filter_upwards [h.1] with t hpos
    simp only [mul_one]
    rw [← mul_assoc, mul_comm (q^n), ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right hpos.le hq.2))) (by positivity))
  rw [integral_const_mul, he, hd, sqrt_one, div_one] at hcomp
  calc
    m 1 ≤ m (√q) / q / q^n := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hcomp
    _ ≤ q^p / q / q^n := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (hsmall q hq) hq0.le) (by positivity)
    _ = q^(p-((n:ℝ)+1)) := by
      rw [rpow_sub hq0, rpow_add hq0, rpow_natCast, rpow_one]
      field_simp

private theorem least_order {m : ℝ → ℝ} {p : ℝ} (hm : 0 < m 1)
    (hsmall : ∀ q ∈ Ioc (0:ℝ) 1, m (√q) ≤ q^p)
    (he : ∃ μ : Measure ℝ, SFinite μ ∧ Law (⌈p⌉₊ - 1) m μ) :
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Law n m μ} (⌈p⌉₊ - 1) := by
  refine ⟨he, ?_⟩
  rintro n ⟨μ, _, h⟩
  rw [Nat.sub_le_iff_le_add, Nat.ceil_le, Nat.cast_add, Nat.cast_one]
  exact h.order_bound hm hsmall

private theorem single_sqrt_le (q : ℝ) (hq : 0 < q) : single (√q) ≤ q := by
  unfold single
  rw [sq_sqrt hq.le]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + q by positivity)]

theorem log_law_least {p : ℝ} (hp : 0 < p) :
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Law n (logPower p) μ} (⌈p⌉₊ - 1) := by
  have h1 : 0 < single 1 := by simpa using single_sqrt_pos 1 zero_lt_one
  refine least_order (m := logPower p) (p := p) (rpow_pos_of_pos h1 p) ?_ (log_law_ceil hp)
  exact fun q hq => rpow_le_rpow (single_sqrt_pos q hq.1).le (single_sqrt_le q hq.1) hp.le

theorem double_law_least {p : ℝ} (hp : 0 < p) :
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Law n (doublePower p) μ} (⌈p⌉₊ - 1) := by
  have h1 : 0 < single 1 := by simpa using single_sqrt_pos 1 zero_lt_one
  refine least_order (m := doublePower p) (p := p)
    (rpow_pos_of_pos (log_pos (lt_add_of_pos_right 1 h1)) p)
    ?_ (double_law_ceil hp)
  intro q hq
  have hq' := single_sqrt_pos q hq.1
  refine rpow_le_rpow (log_nonneg (le_add_of_nonneg_right hq'.le)) ?_ hp.le
  linarith [log_le_sub_one_of_pos (show 0 < 1 + single (√q) by positivity),
    single_sqrt_le q hq.1]

end LogEuler.Plane.Higher
