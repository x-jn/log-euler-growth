/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.FinePlateau
public import LogEuler.Deficit
public import LogEuler.Flux
public import LogEuler.StrainWindow
public import LogEuler.LogContinuation
public import LogEuler.PowerLocal

/-!
# Running gradient lower bounds

The observation horizon need not be contained in the maximal lifespan.
Every witnessed value occurs on a smooth slab with positive duration.
-/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane

def GrowthAt (m : ℝ → ℝ) (f : Field) (T B : ℝ) : Prop :=
  ∃ S ∈ Ioc 0 T, ∃ θ u, Closed m f S θ u ∧ ∃ r ∈ Icc 0 S, B ≤ slope (θ r)

variable {m : ℝ → ℝ} {f : Field} {T B b : ℝ}

theorem GrowthAt.lower (h : GrowthAt m f T B) (hb : b ≤ B) :
    GrowthAt m f T b := by
  obtain ⟨S,hS,θ,u,h,r,hr,hb'⟩ := h
  exact ⟨S,hS,θ,u,h,r,hr,hb.trans hb'⟩

theorem GrowthAt.positive (h : GrowthAt m f T B) (hb : slope f < B) :
    ∃ S ∈ Ioc 0 T, ∃ θ u, Closed m f S θ u ∧ B ≤ slope (θ S) := by
  obtain ⟨S,hS,θ,u,h,r,hr,hb'⟩ := h
  have hp : 0 < r := hr.1.lt_of_ne (by
    rintro rfl
    rw [h.2.1] at hb'
    exact hb.not_ge hb')
  exact ⟨r,⟨hp,hr.2.trans hS.2⟩,θ,u,h.restrict hp hr.2,hb'⟩

theorem growth_of_bounded (hl : Local m) (hc : Continues m) (hf : Rapid f) (hT : 0 < T)
    (hb : b ≤ B)
    (hw : ∀ {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
      (∀ t ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (θ t) z‖ ≤ B) →
      ∃ r ∈ Icc 0 T, b ≤ slope (θ r)) : GrowthAt m f T b := by
  by_cases ha : ∃ θ u, Closed m f T θ u
  · obtain ⟨θ,u,h⟩ := ha
    refine ⟨T,⟨hT,le_rfl⟩,θ,u,h,?_⟩
    by_contra! hn
    exact (hw h fun r hr z => ((h.rapid_at hr).le_slope z).trans
      ((hn r hr).le.trans hb)).elim fun r hr => (hn r hr.1).not_ge hr.2
  have hn : ¬ ∃ θ u, ∀ S : ℝ, 0 < S → Closed m f S θ u := by
    rintro ⟨θ,u,h⟩
    exact ha ⟨θ,u,h T hT⟩
  obtain ⟨U,hU,θ,u,h,_,hbad⟩ := hc.maximal hl hf hn
  have hUT := le_of_not_gt fun h' => ha ⟨θ,u,h T ⟨hT,h'⟩⟩
  obtain ⟨r,hr,z,hz⟩ := hbad b
  obtain ⟨S,hS,hSU⟩ := exists_between hr.2
  have hS' := hr.1.trans_lt hS
  have ht : r ∈ Icc 0 S := ⟨hr.1,hS.le⟩
  have hh := h S ⟨hS',hSU⟩
  exact ⟨S,⟨hS',hSU.le.trans hUT⟩,θ,u,hh,r,ht,hz.le.trans ((hh.rapid_at ht).le_slope z)⟩

namespace Fine

def outer (n : ℕ) : ℕ := 4*n+3
def base (n : ℕ) : ℝ := ((2 : ℕ) : ℝ)^(outer n)
def rate (n : ℕ) : ℝ := gain * (n:ℝ)^2
def cap (n : ℕ) (T : ℝ) : ℝ := base n * exp (rate n * T)
def horizon : ℝ := min (1 / (8 * √π)) (1 / (2*strainConst))

theorem base_ge (n : ℕ) : 1 ≤ base n := one_le_pow₀ (by norm_num)
theorem rate_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rate n :=
  mul_pos gain_pos (by positivity)
theorem horizon_pos : 0 < horizon := by
  have hs := strainConst_pos
  unfold horizon
  positivity

theorem cap_mono {n : ℕ} (hn : 1 ≤ n) {t s : ℝ} (ht : t ≤ s) : cap n t ≤ cap n s :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (rate_pos hn).le))
    (zero_le_one.trans (base_ge n))

theorem cap_ge {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ cap n t :=
  one_le_mul_of_one_le_of_one_le (base_ge n) (one_le_exp (mul_nonneg (rate_pos hn).le ht))

theorem cap_log (n : ℕ) (t : ℝ) :
    log (cap n t) = (4*n+3) * log 2 + rate n * t := by
  unfold cap base outer
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp]
  push_cast
  rfl

theorem scales :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      strainConst * (1 + log (cap n horizon)) ≤ rate n := by
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (max 1 (16*strainConst/gain))
  obtain ⟨hn,h⟩ := max_lt_iff.mp h₀
  refine ⟨n₀,by exact_mod_cast hn.le,fun n h' => ?_⟩
  have hn' : (1:ℝ) ≤ n := hn.le.trans (by exact_mod_cast h')
  have hp : 0 < rate n := rate_pos (by exact_mod_cast hn')
  have h1 : strainConst * (1 + (4*n+3) * log 2) ≤ rate n / 2 := by
    have hle : 1 + (4*n+3) * log 2 ≤ 8*n := by
      nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left hle strainConst_pos.le).trans ?_
    have hl := (div_le_iff₀ gain_pos).mp (h.le.trans
      (show (n₀:ℝ) ≤ n by exact_mod_cast h'))
    unfold rate
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)]
  have hs := strainConst_pos
  have hh := (le_div_iff₀ (by positivity : 0 < 2*strainConst)).mp
    (show horizon ≤ 1/(2*strainConst) from min_le_right _ _)
  rw [cap_log]
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

/-- The core smoothing length can be chosen explicitly of dyadic order
K*n² in the logarithmic radius. -/
theorem choose_core :
    ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → outer n ≤ K*n^2 ∧
      exp (3*rate n*horizon) * (1/(2:ℝ)^(K*n^2)) < 1 / cap n horizon := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,hK⟩ := exists_nat_gt (max 7 ((7 * log 2 + 4*gain*horizon) / log 2))
  obtain ⟨hK₁,hK₂⟩ := max_lt_iff.mp hK
  refine ⟨K, fun n hn => ?_⟩
  have hn' : n ≤ n^2 := by nlinarith
  have ho : outer n ≤ 7*n^2 := by unfold outer; omega
  refine ⟨ho.trans (Nat.mul_le_mul_right _ (by exact_mod_cast hK₁.le)),?_⟩
  have hp := zero_lt_one.trans_le (cap_ge hn horizon_pos.le)
  rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) hp, one_mul,
    ← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) hp.ne', log_exp, cap_log, log_pow]
  have hl : (4*(n:ℝ)+3) * log 2 ≤ 7*(n:ℝ)^2 * log 2 :=
    mul_le_mul_of_nonneg_right (by unfold outer at ho; exact_mod_cast ho : (4*(n:ℝ)+3) ≤ 7*(n:ℝ)^2) ht.le
  push_cast
  unfold rate
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ ht).mp hK₂)
    (by positivity : 0 < (n:ℝ)^2)]

variable {n J : ℕ} {θ : History} {u : ℝ → Point → Point}

theorem sustained (h : Closed single (finePlateau (outer n) J) T θ u)
    (hn : 1 ≤ n) (hj : outer n ≤ J) (ht : T ≤ horizon) {t : ℝ} (hr : t ∈ Icc 0 T) :
    2*rate n ≤ -(fderiv ℝ (u t) 0 (1,0)).1 := by
  have hh := (le_div_iff₀ (by positivity : 0 < 8*√π)).mp
    ((hr.2.trans ht).trans (min_le_left _ _))
  have hsmall : 4*√π*t ≤ 1/2 := by linarith
  rw [rate, ← mul_assoc]
  apply h.deficit_center_strong (fine_odd _ _) (fine_agrees hj) (fine_abs hj) hr hn
  have hd := (h.deficit (fine_odd _ _) (fine_abs hj) hr hsmall).trans (fine_deficit hj)
  refine hd.trans ?_
  rw [outer, show 4*n+3 = 4*n+2+1 by omega, pow_succ]
  exact le_of_eq (by field_simp)

def control (n : ℕ) : ℝ := logConst * 1 * (1 + log (cap n horizon))^2

theorem control_nn (n : ℕ) : 0 ≤ control n :=
  mul_nonneg (mul_nonneg logConst_pos.le zero_le_one) (sq_nonneg _)

/-- With a cap on the running gradient, the strain is close to the
central value on one ball for the entire observation period. -/
theorem window (h : Closed single (finePlateau (outer n) J) T θ u)
    (hn : 1 ≤ n) (hj : outer n ≤ J)
    (he : strainConst * (1 + log (cap n horizon)) ≤ rate n)
    (hb : ∀ t ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (θ t) z‖ ≤ cap n horizon)
    (t : ℝ) (hr : t ∈ Icc 0 T) :
    (∀ x y, ‖u t x - u t y‖ ≤ control n * ‖x - y‖) ∧
    ∀ x : Point, ‖x‖ ≤ 1 / cap n horizon →
      |-(fderiv ℝ (u t) x (1,0)).1 - (-(fderiv ℝ (u t) 0 (1,0)).1)| ≤ rate n := by
  have hm := cap_ge hn horizon_pos.le
  have hp := zero_lt_one.trans_le hm
  have hm' : cap n horizon * (1 / cap n horizon) = 1 := by field_simp
  have hv := (h.2.2.2.2.2 t hr).2.1
  have hf := h.rapid_at hr
  have h₀ := (h.bound_iff hr zero_le_one).mpr (fine_abs hj)
  refine ⟨hv.single_lipschitz hf zero_le_one hm h₀ (by rw [one_mul]; exact hb t hr),?_⟩
  intro x hx
  refine (hv.strain_window hf hm (by positivity) hm'.ge h₀ (hb t hr) hx).trans ?_
  rwa [hm', log_one, add_zero, mul_one]

end Fine
end LogEuler.Plane
