/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Symbol
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single-band obstruction for logarithmic enhancement

The input is an amplitude bound and a bound on the total stretch. The conclusion
concerns the numerical gain `a * m (R / width ℓ)` only. It requires no hypothesis
about existence of approximate or true solutions.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace LogEuler.Strip

/-- Initial width on the power-law construction's scale. -/
def width (ℓ : ℝ) := exp (-√ℓ)

/-- Comparison scale for the logarithm (or iterated logarithm) of the stretch. -/
def budget (c ℓ : ℝ) := exp (c * √ℓ)

private theorem width_pos (ℓ : ℝ) : 0 < width ℓ := exp_pos _

private theorem single_nonneg (r : ℝ) : 0 ≤ single r :=
  log_nonneg (by linarith [sq_nonneg r])

private theorem single_upper {ℓ R q : ℝ} (hq : 1 ≤ q) (hℓ : √ℓ ≤ q)
    (hp : 0 < R) (hR : log R ≤ q) : single (R / width ℓ) ≤ 5 * q := by
  have hd : 0 < R / width ℓ := div_pos hp (width_pos _)
  have h : R / width ℓ ≤ exp (2 * q) := by
    calc
      R / width ℓ = exp (log (R / width ℓ)) := (exp_log hd).symm
      _ ≤ exp (2 * q) := by
        rw [exp_le_exp, log_div hp.ne' (width_pos ℓ).ne', width, log_exp]
        linarith
  have h' : 1 ≤ exp (2 * q) := one_le_exp (by linarith)
  have hm : 1 + (R / width ℓ) ^ 2 ≤ 2 * exp (2 * q) ^ 2 := by
    have hs := pow_le_pow_left₀ hd.le h 2
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h' 2
    linarith
  unfold single
  apply (log_le_log (by positivity) hm).trans
  rw [log_mul (by norm_num) (by positivity), log_pow, log_exp]
  norm_num
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem double_upper {ℓ R q : ℝ} (hq : 1 ≤ q) (hℓ : √ℓ ≤ q)
    (hp : 0 < R) (hR : log R ≤ exp q) :
    log (1 + single (R / width ℓ)) ≤ 6 * q := by
  have he : 1 ≤ exp q := one_le_exp (by linarith)
  have hs := single_upper he (hℓ.trans (by linarith [add_one_le_exp q])) hp hR
  apply (log_le_log (by linarith [single_nonneg (R / width ℓ)])
    (show 1 + single (R / width ℓ) ≤ 6 * exp q by linarith)).trans
  rw [log_mul (by norm_num) (by positivity), log_exp]
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]

private theorem gain_identity (ℓ c s d : ℝ) :
    width ℓ ^ s * budget c ℓ ^ d = exp ((c * d - s) * √ℓ) := by
  rw [width, budget, ← Real.exp_mul, ← Real.exp_mul, ← exp_add]
  congr 1
  ring

variable {ι : Type*} {l : Filter ι} {L a R : ι → ℝ} {c d s A : ℝ}

private theorem budget_large (hL : Tendsto L l atTop) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ i in l, 1 ≤ budget c (L i) ∧ √(L i) ≤ budget c (L i) ∧
      C * L i ≤ budget c (L i) := by
  have hm := ((tendsto_exp_mul_div_rpow_atTop 2 c hc).comp
    (tendsto_sqrt_atTop.comp hL)).eventually (eventually_ge_atTop (max C 1))
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hm] with i hi hb
  simp only [Function.comp_apply, Real.rpow_two, Real.sq_sqrt (show 0 ≤ L i by linarith)] at hb
  have hp : 0 < L i := by linarith
  have hle : L i ≤ budget c (L i) := by
    simpa only [one_mul, budget] using
      (le_div_iff₀ hp).mp ((le_max_right C 1).trans hb)
  refine ⟨hi.trans hle, le_trans ?_ hle, (le_div_iff₀ hp).mp ((le_max_left C 1).trans hb)⟩
  nlinarith [Real.sq_sqrt hp.le, sq_nonneg (√(L i) - 1)]

private theorem decay (hL : Tendsto L l atTop) (hs : c * d < s) (p : ℝ) :
    Tendsto (fun i => L i ^ p * exp ((c * d - s) * √(L i))) l (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * p)
    (s - c * d) (by linarith)).comp (tendsto_sqrt_atTop.comp hL)
  apply hh.congr'
  filter_upwards [hL.eventually (eventually_ge_atTop 0)] with i hi
  simp only [Function.comp_apply, Real.rpow_mul (sqrt_nonneg _) 2 p,
    Real.rpow_two, Real.sq_sqrt hi, neg_sub]

private theorem weighted {z : ι → ℝ} (hL : Tendsto L l atTop)
    (hd : 0 ≤ d) (hs : c * d < s) (p : ℝ)
    (ha : ∀ᶠ i in l, |a i| ≤ A * width (L i) ^ s)
    (hz : ∀ᶠ i in l, 0 ≤ z i ∧ z i ≤ 6 * budget c (L i)) :
    Tendsto (fun i => L i ^ p * (a i * z i ^ d)) l (𝓝 0) := by
  have hh := (decay hL hs p).const_mul (A * (6 : ℝ) ^ d)
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hL.eventually (eventually_ge_atTop 0), ha, hz] with i hi hA hB
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hi p),
    abs_of_nonneg (rpow_nonneg hB.1 d)]
  calc
    _ ≤ L i ^ p * (A * width (L i) ^ s * (6 * budget c (L i)) ^ d) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hA (rpow_le_rpow hB.1 hB.2 hd) (rpow_nonneg hB.1 _)
          ((abs_nonneg _).trans hA)) (rpow_nonneg hi _)
    _ = A * (6 : ℝ) ^ d * (L i ^ p * exp ((c * d - s) * √(L i))) := by
      rw [← gain_identity, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (show
        0 ≤ budget c (L i) from (exp_pos _).le)]
      ring

/-- A first-derivative test on the *sum*, without assuming derivative bounds
for the individual summands. All profiles have a common maximum at the origin.
The ith profile vanishes somewhere within a constant times its own width.
Nonnegativity of the deficits prevents cancellation at those test points. -/
theorem profile_width {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ι → E → ℝ} {x : ι → E} {C : ℝ}
    (hL : Tendsto L l atTop) (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hq : ∀ i y, 0 ≤ q i y ∧ q i y ≤ 1) (h0 : ∀ i, q i 0 = 1)
    (hcut : ∀ᶠ i in l, ‖x i‖ ≤ C * width (L i) ∧ q i (x i) = 0)
    (hdiff : DifferentiableAt ℝ (fun y => ∑' i, a i * q i y) (0 : E)) :
    ∃ B : ℝ, ∀ᶠ i in l, |a i| ≤ B * width (L i) := by
  have hw : Tendsto (fun i => width (L i)) l (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_sqrt_atTop.comp hL))
  have hx : Tendsto x l (𝓝 0) := by
    have h := hw.const_mul C
    rw [mul_zero] at h
    exact squeeze_zero_norm' (hcut.mono fun _ hi => hi.1) h
  have hsum (y : E) : Summable (fun i => a i * q i y) :=
    hs.of_nonneg_of_le (fun i => mul_nonneg (ha i) (hq i y).1) (fun i =>
      (mul_le_mul_of_nonneg_left (hq i y).2 (ha i)).trans_eq (mul_one _))
  obtain ⟨D, hD, hbd⟩ := hdiff.isBigO_sub.exists_pos
  refine ⟨D * C, ?_⟩
  filter_upwards [hcut, hx.eventually hbd.bound] with i hi hb
  simp only [sub_zero, Real.norm_eq_abs] at hb
  have hdrop := ((hsum 0).sub (hsum (x i))).le_tsum i (fun j _ => by
    rw [h0 j, mul_one]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hq j (x i)).2 (ha j)).trans_eq
      (mul_one _)))
  rw [hi.2, mul_zero, sub_zero, h0 i, mul_one, (hsum 0).tsum_sub (hsum (x i))] at hdrop
  rw [abs_of_nonneg (ha i), mul_assoc]
  apply hdrop.trans
  rw [abs_sub_comm] at hb
  exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hi.1 hD.le))

/-- At amplitude scale `w^s`, even exponential growth of the log stretch in
`√ℓ` is insufficient if its exponent times `d` is strictly below `s`. -/
theorem logPower_fast (hL : Tendsto L l atTop) (hc : 0 < c)
    (hd : 0 < d) (hs : c * d < s) (p : ℝ)
    (ha : ∀ᶠ i in l, |a i| ≤ A * width (L i) ^ s)
    (hR : ∀ᶠ i in l, 0 < R i ∧ log (R i) ≤ budget c (L i)) :
    Tendsto (fun i => L i ^ p * (a i * logPower d (R i / width (L i)))) l (𝓝 0) := by
  refine weighted (z := fun i => single (R i / width (L i))) hL hd.le hs p ha ?_
  filter_upwards [budget_large hL hc 1, hR] with i hb hr
  exact ⟨single_nonneg _, (single_upper hb.1 hb.2.1 hr.1 hr.2).trans
    (by linarith [hb.1])⟩

/-- For the double logarithm one more exponential of stretch is allowed. -/
theorem doublePower_fast (hL : Tendsto L l atTop) (hc : 0 < c)
    (hd : 0 < d) (hs : c * d < s) (p : ℝ)
    (ha : ∀ᶠ i in l, |a i| ≤ A * width (L i) ^ s)
    (hR : ∀ᶠ i in l, 0 < R i ∧ log (R i) ≤ exp (budget c (L i))) :
    Tendsto (fun i => L i ^ p * (a i * doublePower d (R i / width (L i)))) l (𝓝 0) := by
  refine weighted (z := fun i => log (1 + single (R i / width (L i)))) hL hd.le hs p ha ?_
  filter_upwards [budget_large hL hc 1, hR] with i hb hr
  exact ⟨log_nonneg (le_add_of_nonneg_right (single_nonneg _)),
    double_upper hb.1 hb.2.1 hr.1 hr.2⟩

/-- Xu's power-law construction has `log R = O(ℓ)`. Even the first-derivative
amplitude restriction `|a| ≤ A*w` already kills every fixed power of `ℓ` here.
This statement also applies along natural-number scale sequences. -/
theorem xu_limits (hL : Tendsto L l atTop) {C δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (p : ℝ) (ha : ∀ᶠ i in l, |a i| ≤ A * width (L i))
    (hR : ∀ᶠ i in l, 0 < R i ∧ log (R i) ≤ C * L i) :
    Tendsto (fun i => L i ^ p * (a i * single (R i / width (L i)))) l (𝓝 0) ∧
    Tendsto (fun i => L i ^ p * (a i * logPower δ (R i / width (L i)))) l (𝓝 0) ∧
    Tendsto (fun i => L i ^ p * (a i * doublePower γ (R i / width (L i)))) l (𝓝 0) := by
  have ha' : ∀ᶠ i in l, |a i| ≤ A * width (L i) ^ (1 : ℝ) := by simpa using ha
  have hr (b : ℝ) (hb : 0 < b) : ∀ᶠ i in l, 0 < R i ∧ log (R i) ≤ budget b (L i) := by
    filter_upwards [budget_large hL hb C, hR] with i hi hj
    exact ⟨hj.1, hj.2.trans hi.2.2⟩
  have hs (b : ℝ) (hb : 0 < b) : (1 / (2 * b)) * b < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨?_, logPower_fast hL (by positivity) hδ (hs δ hδ) p ha' (hr _ (by positivity)),
    doublePower_fast hL (by positivity) hγ (hs γ hγ) p ha' ?_⟩
  · simpa only [logPower, Real.rpow_one] using
      logPower_fast hL (by positivity) zero_lt_one (hs 1 zero_lt_one) p ha' (hr _ (by positivity))
  · filter_upwards [hr (1 / (2 * γ)) (by positivity)] with i hi
    exact ⟨hi.1, hi.2.trans (by linarith [add_one_le_exp (budget (1 / (2 * γ)) (L i))])⟩

/-- Every fixed derivative-order amplitude test at the initial width.
This is a scalar size condition only. -/
def Flat (l : Filter ι) (L a : ι → ℝ) : Prop :=
  ∀ n : ℕ, ∃ A : ℝ, ∀ᶠ i in l, |a i| ≤ A * width (L i) ^ n

/-- Existence of an amplitude family passing all those tests while supplying
unit numerical gain at every sufficiently late scale. -/
def Sustained (l : Filter ι) (L R : ι → ℝ) (m : ℝ → ℝ) : Prop :=
  ∃ a, Flat l L a ∧ ∀ᶠ i in l, 1 ≤ |a i| * m (R i / width (L i))

private theorem necessary {z : ι → ℝ} (hL : Tendsto L l atTop) (hd : 0 < d)
    (hz : ∀ i, 0 ≤ z i) (ha : Flat l L a)
    (hg : ∀ᶠ i in l, 1 ≤ |a i| * z i ^ d) :
    ∀ᶠ i in l, 6 * budget c (L i) < z i := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c * d)
  obtain ⟨B, hB⟩ := ha n
  let y (i : ι) := min (z i) (6 * budget c (L i))
  have hy : ∀ᶠ i in l, 0 ≤ y i ∧ y i ≤ 6 * budget c (L i) := by
    filter_upwards with i
    exact ⟨le_min (hz i) (mul_nonneg (by norm_num) (exp_pos _).le), min_le_right _ _⟩
  have hB' : ∀ᶠ i in l, |(|a i|)| ≤ B * width (L i) ^ (n : ℝ) := by
    simpa only [abs_abs, Real.rpow_natCast] using hB
  have ht := weighted hL hd.le hn 0 hB' hy
  simp only [rpow_zero, one_mul] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, hg] with i hi hgi
  by_contra! h
  rw [show y i = z i from min_eq_left h] at hi
  exact hi.not_ge hgi

private theorem sufficient {z : ι → ℝ} (hd : 0 < d)
    (hz : ∀ c : ℝ, 0 < c → ∀ᶠ i in l, budget c (L i) ≤ z i) :
    Flat l L (fun i => (z i ^ d)⁻¹) ∧ ∀ᶠ i in l, 1 ≤ |(z i ^ d)⁻¹| * z i ^ d := by
  constructor
  · intro n
    let b : ℝ := ((n : ℝ) + 1) / d
    refine ⟨1, ?_⟩
    filter_upwards [hz b (by unfold b; positivity)] with i hi
    have hp : 0 < budget b (L i) := exp_pos _
    have ht := Real.rpow_pos_of_pos (hp.trans_le hi) d
    rw [one_mul, abs_of_pos (inv_pos.mpr ht), inv_le_iff_one_le_mul₀ ht,
      ← Real.rpow_natCast]
    calc
      1 ≤ exp ((b * d - (n : ℝ)) * √(L i)) := by
        apply one_le_exp
        rw [show b * d = (n : ℝ) + 1 from div_mul_cancel₀ _ hd.ne', add_sub_cancel_left]
        positivity
      _ = _ := (gain_identity (L i) b n d).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hi hd.le)
        (rpow_nonneg (width_pos _).le _)
  · filter_upwards [hz 1 zero_lt_one] with i hi
    have ht := Real.rpow_pos_of_pos ((show 0 < budget 1 (L i) from exp_pos _).trans_le hi) d
    rw [abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']

private theorem single_lower {ℓ r q : ℝ} (hq : 0 ≤ q) (hp : 0 < r) (hR : q ≤ log r) :
    q ≤ single (r / width ℓ) := by
  have hr := div_pos hp (width_pos ℓ)
  calc
    q ≤ log ((r / width ℓ) ^ 2) := by
      rw [log_pow, log_div hp.ne' (width_pos ℓ).ne', width, log_exp]
      norm_num
      linarith [sqrt_nonneg ℓ]
    _ ≤ _ := log_le_log (pow_pos hr 2) (le_add_of_nonneg_left zero_le_one)

/-- Sharp growth condition for compatibility of a single log-power band with
all fixed-order width tests. The right side requires the stretch to outrun
`exp(exp(c√ℓ))` eventually for *every* positive `c`. -/
theorem logPower_sustained_iff (hL : Tendsto L l atTop) (hd : 0 < d)
    (hR : ∀ᶠ i in l, 0 < R i) :
    Sustained l L R (logPower d) ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ i in l, budget c (L i) ≤ log (R i) := by
  let z (i : ι) := single (R i / width (L i))
  constructor
  · rintro ⟨a, ha, hg⟩ b hb
    have ht := necessary (c := b) (z := z) hL hd (fun i => single_nonneg _) ha hg
    filter_upwards [ht, hR, budget_large hL hb 1] with i hi hp hq
    by_contra! hr
    have hu := single_upper hq.1 hq.2.1 hp hr.le
    unfold z at hi
    linarith [hq.1]
  · intro h
    refine ⟨_, sufficient (z := z) hd ?_⟩
    intro b hb
    filter_upwards [h b hb, hR] with i hi hp
    exact single_lower (exp_pos _).le hp hi

/-- The same exact compatibility criterion for the single logarithm. -/
theorem single_sustained_iff (hL : Tendsto L l atTop) (hR : ∀ᶠ i in l, 0 < R i) :
    Sustained l L R single ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ i in l, budget c (L i) ≤ log (R i) := by
  rw [show single = logPower 1 by funext r; simp [logPower]]
  exact logPower_sustained_iff hL zero_lt_one hR

/-- Sharp growth condition for a double-log-power band. Here the required
stretch is one entire exponential larger than for a log-power band. -/
theorem doublePower_sustained_iff (hL : Tendsto L l atTop) (hd : 0 < d)
    (hR : ∀ᶠ i in l, 0 < R i) :
    Sustained l L R (doublePower d) ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ i in l, exp (budget c (L i)) ≤ log (R i) := by
  let z (i : ι) := log (1 + single (R i / width (L i)))
  constructor
  · rintro ⟨a, ha, hg⟩ b hb
    have ht := necessary (c := b) (z := z) hL hd
      (fun i => log_nonneg (le_add_of_nonneg_right (single_nonneg _))) ha hg
    filter_upwards [ht, hR, budget_large hL hb 1] with i hi hp hq
    by_contra! hr
    exact hi.not_ge (double_upper hq.1 hq.2.1 hp hr.le)
  · intro h
    refine ⟨_, sufficient (z := z) hd ?_⟩
    intro b hb
    filter_upwards [h b hb, hR] with i hi hp
    have hl := single_lower (ℓ := L i) (exp_pos _).le hp hi
    calc
      _ = log (exp (budget b (L i))) := (log_exp _).symm
      _ ≤ _ := log_le_log (exp_pos _) (hl.trans (le_add_of_nonneg_left zero_le_one))

/-! ## Summing independent bands

An upper bound by the *sum* of the single-band gains has a separate limitation.
One finite weighted amplitude moment suffices for the estimate. No common
orientation, separation, or time independence of the stretches is required.
-/

/-- Constants controlling the exact symbols by one logarithm plus a constant. -/
def LogBound (m : ℝ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ r, 0 ≤ m r ∧ m r ≤ K * (1 + single r)

theorem single_bound : LogBound single 1 :=
  ⟨zero_le_one, fun r => ⟨single_nonneg r, by linarith⟩⟩

theorem logPower_bound (hd : 0 < d) (hu : d ≤ 1) : LogBound (logPower d) 1 := by
  refine ⟨zero_le_one, fun r => ⟨rpow_nonneg (single_nonneg r) d, ?_⟩⟩
  calc
    _ ≤ (1 + single r) ^ d := rpow_le_rpow (single_nonneg r)
      (le_add_of_nonneg_left zero_le_one) hd.le
    _ ≤ (1 + single r) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (single_nonneg r)) hu
    _ = _ := by rw [rpow_one, one_mul]

theorem doublePower_bound (hd : 0 < d) : LogBound (doublePower d) (d ^ d) := by
  refine ⟨rpow_nonneg hd.le _, fun r => ?_⟩
  have hp : 0 ≤ 1 + single r := by linarith [single_nonneg r]
  have hl := log_nonneg (le_add_of_nonneg_right (single_nonneg r))
  refine ⟨rpow_nonneg hl _, ?_⟩
  have h := log_le_rpow_div hp (inv_pos.mpr hd)
  rw [div_inv_eq_mul, mul_comm] at h
  calc
    _ ≤ (d * (1 + single r) ^ d⁻¹) ^ d := rpow_le_rpow hl h hd.le
    _ = _ := by rw [Real.mul_rpow hd.le (rpow_nonneg hp _), rpow_inv_rpow hp hd.ne']

/-- On a scale ladder growing at least quadratically in the index, already
the first width condition guarantees the weighted summability needed below. -/
theorem moment_summable {u b : ℕ → ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ u n)
    (hb : ∀ᶠ n in atTop, |b n| ≤ A * width (u n)) :
    Summable (fun n => |b n| * (1 + √(u n))) := by
  have hh := summable_geometric_of_lt_one (exp_pos (-1 / 2)).le
    (exp_lt_one_iff.mpr (by norm_num))
  apply (hh.mul_left (2 * |A|)).of_norm_bounded_eventually_nat
  filter_upwards [hu, hb] with n hn hbn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |b n| * (1 + √(u n)))]
  have he : |b n| ≤ |A| * exp (-√(u n)) :=
    hbn.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (width_pos _).le)
  calc
    _ ≤ |A| * exp (-√(u n)) * (2 * exp (√(u n) / 2)) :=
      mul_le_mul he (by linarith [add_one_le_exp (√(u n) / 2)]) (by positivity) (by positivity)
    _ = 2 * |A| * exp (-√(u n) + √(u n) / 2) := by rw [exp_add]; ring
    _ ≤ 2 * |A| * exp (-1 / 2) ^ n := by
      rw [← exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith [Real.le_sqrt_of_sq_le hn])) (by positivity)

variable {m : ℝ → ℝ} {K X : ℝ}

/-- The full positive series converges and obeys a linear bound in the common
log stretch. This checks convergence independently of the totalized sum. -/
theorem sum_bound (hm : LogBound m K) (hX : 0 ≤ X)
    (hM : Summable (fun i => |a i| * (1 + √(L i))))
    (hR : ∀ i, 0 < R i ∧ log (R i) ≤ X) :
    Summable (fun i => |a i| * m (R i / width (L i))) ∧
    (∑' i, |a i| * m (R i / width (L i))) ≤
      6 * K * (1 + X) * ∑' i, |a i| * (1 + √(L i)) := by
  have hb (i : ι) : |a i| * m (R i / width (L i)) ≤
      6 * K * (1 + X) * (|a i| * (1 + √(L i))) := by
    have hp := sqrt_nonneg (L i)
    have hx : X ≤ (1 + X) * (1 + √(L i)) := by nlinarith
    have h1 : 1 ≤ (1 + X) * (1 + √(L i)) := by nlinarith
    have h2 : √(L i) ≤ (1 + X) * (1 + √(L i)) := by nlinarith
    have hs := single_upper h1 h2 (hR i).1 ((hR i).2.trans hx)
    calc
      _ ≤ |a i| * (K * (1 + single (R i / width (L i)))) :=
        mul_le_mul_of_nonneg_left (hm.2 _).2 (abs_nonneg _)
      _ ≤ |a i| * (K * (6 * ((1 + X) * (1 + √(L i))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm.1) (abs_nonneg _)
      _ = _ := by ring
  have hh := hM.mul_left (6 * K * (1 + X))
  have hg := hh.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hm.2 _).1) hb
  refine ⟨hg, ?_⟩
  simpa only [tsum_mul_left] using hg.tsum_le_tsum hb hh

open Set

/-- A conditional obstruction for an additive model. If the growth of the
common log stretch is bounded by a constant times one plus the summed gains,
it stays bounded on bounded time intervals. No estimate of this form for the
strain of a general solution of the transport equation is assumed elsewhere. -/
theorem additive_bound {T : ℝ} {x v : ℝ → ℝ} {r : ℝ → ι → ℝ}
    (hm : LogBound m K) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hM : Summable (fun i => |a i| * (1 + √(L i))))
    (hcont : ContinuousOn x (Icc 0 T))
    (hdiff : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (hx : ∀ t ∈ Ioo 0 T, 0 ≤ x t)
    (hr : ∀ t ∈ Ioo 0 T, ∀ i, 0 < r t i ∧ log (r t i) ≤ x t)
    (hv : ∀ t ∈ Ioo 0 T, v t ≤ A * (1 + ∑' i, |a i| * m (r t i / width (L i)))) :
    1 + x T ≤ (1 + x 0) *
      exp ((A * (1 + 6 * K * ∑' i, |a i| * (1 + √(L i)))) * T) := by
  let M := ∑' i, |a i| * (1 + √(L i))
  let D := A * (1 + 6 * K * M)
  have hlin (t : ℝ) (ht : t ∈ Ioo 0 T) : v t ≤ D * (1 + x t) := by
    have hs := (sum_bound hm (hx t ht) hM (hr t ht)).2
    calc
      _ ≤ A * (1 + 6 * K * (1 + x t) * M) :=
        (hv t ht).trans (mul_le_mul_of_nonneg_left (add_le_add_right hs 1) hA)
      _ ≤ A * ((1 + x t) + 6 * K * (1 + x t) * M) :=
        mul_le_mul_of_nonneg_left (by linarith [hx t ht]) hA
      _ = D * (1 + x t) := by unfold D; ring
  let F := fun t => (1 + x t) * exp (-D * t)
  have hf : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun t => v t * exp (-D * t) + (1 + x t) * (exp (-D * t) * (-D)))
    · exact (continuousOn_const.add hcont).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Icc]
      intro t ht
      have he : HasDerivAt (fun y => exp (-D * y)) (exp (-D * t) * (-D)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-D)).exp
      exact (((hdiff t ht).const_add 1).mul he).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      nlinarith [mul_le_mul_of_nonneg_right (hlin t ht) (exp_pos (-D * t)).le]
  have h := hf (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change (1 + x T) * exp (-D * T) ≤ (1 + x 0) * exp (-D * 0) at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, mul_zero, exp_zero, mul_one] at h
  exact (div_le_iff₀ (exp_pos _)).mp h

end LogEuler.Strip
