/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.SuperGrowth

/-! Amplification measured against the actual gradient of the datum. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane

def UnitDatum (f : Field) : Prop :=
  Rapid f ∧ HasCompactSupport f ∧ Function.support f ⊆ Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) ×ˢ Icc (-((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) ∧
    OddOdd f ∧ agrees f ∧ (∀ z, |f z| ≤ 1) ∧ f (1,1) = 1

namespace Fine

private theorem large_base (n₀ : ℕ) (B : ℝ) :
    ∃ n ≥ n₀, B < base n := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < 1/(|B|+1)) (by norm_num : (1/2:ℝ) < 1)
  rw [div_pow,one_pow,one_div,one_div,inv_lt_inv₀ (by positivity) (by positivity)] at hk
  refine ⟨max n₀ k,le_max_left _ _,?_⟩
  exact lt_of_lt_of_le ((lt_add_of_le_of_pos (le_abs_self B) zero_lt_one).trans hk)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by unfold outer; omega))

private theorem scale_bound {n : ℕ} (hn : 1 ≤ n) {M C : ℝ}
    (hC : 1 ≤ C) (hl : base n ≤ M) (hu : M ≤ C * base n) :
    gain / (log C + 7)^2 * (log M)^2 ≤ rate n := by
  have hb := zero_lt_one.trans_le (base_ge n)
  have hh := hb.trans_le hl
  have hc := zero_lt_one.trans_le hC
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_nonneg hC
  have hbase : log (base n) ≤ 7*n := by
    unfold base outer
    rw [log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu' : log M ≤ (log C + 7)*n := by
    have ha := log_le_log hh hu
    rw [log_mul hc.ne' hb.ne'] at ha
    nlinarith
  have hs := pow_le_pow_left₀ (log_nonneg ((base_ge n).trans hl)) hu' 2
  rw [mul_pow] at hs
  have hg := gain_pos
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ gain / (log C + 7)^2)).trans_eq ?_
  unfold rate
  field_simp

end Fine

/-- Every sufficiently short observation horizon works for the very same
datum. The smooth time of the record can be earlier than the horizon. -/
theorem super_amplification :
    ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f : Field, UnitDatum f ∧
      B < slope f ∧ ∀ T ∈ Ioc 0 τ, GrowthAt single f T
        (slope f / C * exp (c * (log (slope f))^2 * T)) := by
  obtain ⟨K,n₀,hn₀,hK⟩ := Fine.common_family
  obtain ⟨C,hC,hbound⟩ := fine_slope_upper
  have hC' := zero_lt_one.trans_le hC
  have hc := log_nonneg hC
  have hg := gain_pos
  refine ⟨gain / (log C + 7)^2,C,Fine.horizon,by positivity,hC,Fine.horizon_pos,fun B => ?_⟩
  obtain ⟨n,hn,hb⟩ := Fine.large_base n₀ B
  obtain ⟨hj,hw⟩ := hK n hn
  let f := finePlateau (Fine.outer n) (K*n^2)
  have hl : Fine.base n ≤ slope f := fine_slope_lower hj
  have hu : slope f ≤ C * Fine.base n := hbound _ _ hj
  have hs := Fine.scale_bound (hn₀.trans hn) hC hl hu
  have hd : slope f / C ≤ Fine.base n := (div_le_iff₀ hC').mpr (hu.trans_eq (mul_comm _ _))
  refine ⟨f,⟨fine_rapid _ _,fine_compact _ _,fine_support _ _,fine_odd _ _,
    fine_agrees hj,fine_abs hj,fine_one _ _⟩,hb.trans_le hl,fun T ht => ?_⟩
  exact (hw T ht).lower (mul_le_mul hd
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs ht.1.le)) (exp_pos _).le
      (zero_le_one.trans (Fine.base_ge _)))

private theorem record_time {f : Field} {T p : ℝ} {θ : History} {u : ℝ → Point → Point}
    (hf : UnitDatum f) (hp : 1 < p) (h : Closed single f T θ u)
    (hl : 1 ≤ log (slope f)) (hm : 0 < slope f) (hb : slope f ^ p ≤ slope (θ T)) :
    (p-1) / (2*(1+p)*logConst) ≤ T * log (slope f) := by
  let L := log (slope f)
  have h₁ : 1 ≤ L := hl
  have h₂ : 1 ≤ slope f := (one_le_exp (zero_le_one.trans hl)).trans_eq (exp_log hm)
  have h₃ : 1 ≤ slope (θ T) := (one_le_rpow h₂ (zero_lt_one.trans hp).le).trans hb
  have hh := h.log_reciprocal zero_lt_one hf.2.2.2.2.2.1 (t := T) ⟨h.1.le,le_rfl⟩
  simp only [level,div_one,max_eq_right h₂,max_eq_right h₃,mul_one] at hh
  have hx := log_le_log (rpow_pos_of_pos hm p) hb
  rw [log_rpow hm] at hx
  have hp' := zero_lt_one.trans hp
  have hL : 0 < L := zero_lt_one.trans_le h₁
  have ha : (1+L)⁻¹ - (1+p*L)⁻¹ ≤ logConst*T := by
    have hy := inv_anti₀ (show 0 < 1+p*L by positivity) (add_le_add_right hx 1)
    unfold L at *
    linarith
  have he : (1+L)⁻¹ - (1+p*L)⁻¹ = (p-1)*L/((1+L)*(1+p*L)) := by
    field_simp
    ring
  rw [he] at ha
  have hc := logConst_pos
  calc
    _ = ((p-1)*L / ((2*L)*((1+p)*L))) * L / logConst := by field_simp
    _ ≤ (logConst*T)*L/logConst := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans ?_ ha) hL.le) hc.le
      exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp.le) hL.le)
        (by positivity) (mul_le_mul (by linarith) (by linarith)
          (by positivity) (by positivity))
    _ = _ := by unfold L; field_simp

/-- For every power p>1 the first attainment occurs on the scale
1/log M, where M is the actual initial slope. The upper time constant
is at most linear in p. -/
theorem arbitrary_power :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 < p → ∀ B : ℝ, ∃ f T θ u,
      UnitDatum f ∧ max B 1 < slope f ∧ Closed single f T θ u ∧
      (p-1) / (2*(1+p)*logConst) ≤ T * log (slope f) ∧
      T * log (slope f) ≤ C*p ∧ slope (θ T) = slope f ^ p ∧
      ∀ t ∈ Ico 0 T, slope (θ t) < slope f ^ p := by
  obtain ⟨c,C,τ,hc,hC,hτ,hd⟩ := super_amplification
  refine ⟨c⁻¹,by positivity,fun p hp B => ?_⟩
  have hp' := zero_lt_one.trans hp
  obtain ⟨f,hf,hb,hr⟩ := hd (max (max B C) (exp (max 1 (p/(c*τ)))))
  simp only [max_lt_iff] at hb
  obtain ⟨⟨hB,hM⟩,he⟩ := hb
  have hM' := hC.trans_lt hM
  have hm := zero_lt_one.trans hM'
  let L := log (slope f)
  have hL : max 1 (p/(c*τ)) < L := (lt_log_iff_exp_lt hm).mpr he
  have hL' : 1 < L := (le_max_left _ _).trans_lt hL
  have hl := zero_lt_one.trans hL'
  let T := p/(c*L)
  have ht : T ∈ Ioc 0 τ := by
    have hv := (div_lt_iff₀ (by positivity : 0 < c*τ)).mp
      ((le_max_right _ _).trans_lt hL)
    exact ⟨by unfold T; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hc' := zero_lt_one.trans_le hC
  have hpow : slope f ^ p ≤ slope f / C * exp (c * (log (slope f))^2 * T) := by
    rw [rpow_def_of_pos hm,show c * (log (slope f))^2 * T = log (slope f)*p by
      change c*L^2*T = L*p
      unfold T
      field_simp]
    exact le_mul_of_one_le_left (exp_pos _).le ((one_le_div hc').mpr hM.le)
  have hh : slope f < slope f ^ p := by
    simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt hM' hp
  obtain ⟨S,hS,θ,u,hw,hs⟩ := ((hr T ht).lower hpow).positive hh
  obtain ⟨r,hr',he',he''⟩ := hw.first_slope hh hs
  have h := hw.restrict hr'.1 hr'.2
  refine ⟨f,r,θ,u,hf,max_lt hB hM',h,record_time hf hp h hL'.le hm he'.ge,
    (mul_le_mul_of_nonneg_right (hr'.2.trans hS.2) hl.le).trans_eq ?_,he',he''⟩
  unfold T
  field_simp

end LogEuler.Plane
