/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Precision.Core

/-! Select the center strain before the length of the observation interval. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Precision

open Steady

/-- A rate obtained at vanishing defect, prior to choosing the slab. -/
def Available (M d : ℝ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ δ : ℝ, 0 < δ →
    ∃ A : Field, Control A (M/2) H δ ∧
      |-(fderiv ℝ (vel A) 0 (1,0)).1 - d| ≤ δ

theorem op_le_of_rate {v : Point → Point} {a : ℝ}
    (ha : 0 ≤ a) (hv : ∀ x y, ‖v x - v y‖ ≤ a * ‖x-y‖) (x : Point) :
    ‖fderiv ℝ v x‖ ≤ a := by
  have hl : LipschitzWith ⟨a,ha⟩ v := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,dist_eq_norm]; exact hv x y
  exact norm_fderiv_le_of_lipschitz ℝ hl

theorem direction_le (D : Point →L[ℝ] Point) : |(D (1,0)).1| ≤ ‖D‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le _).trans ((D.le_opNorm (1,0)).trans_eq (by simp [Prod.norm_def]))

private theorem upper_rate : ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : ℝ} {A : Field}, exp 1 ≤ M →
    Datum A → slope A ≤ M/2 → -(fderiv ℝ (vel A) 0 (1,0)).1 ≤ C * log M ^ 2 := by
  obtain ⟨C,hC,h⟩ := single_estimate
  refine ⟨1 + 4*C,le_add_of_nonneg_right (by positivity),?_⟩
  intro M A he hA hm
  have hM := (one_le_exp zero_le_one).trans he
  have hl := (le_log_iff_exp_le (zero_lt_one.trans_le hM)).mpr he
  have hv : Velocity single A (vel A) := hA.1.single_convolution
  have hLip := h hv hA.1 1 M zero_lt_one hM hA.2.2.2.2.1
    (fun z => (hA.1.le_slope z).trans (by linarith))
  rw [logScale, show (1:ℝ)+1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hLip
  refine (neg_le_abs _).trans ((direction_le _).trans
    ((op_le_of_rate (by positivity) hLip 0).trans ?_))
  have hsq : (1+log M)^2 ≤ (2*log M)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  nlinarith only [mul_le_mul_of_nonneg_left hsq hC.le,sq_nonneg (log M)]

private theorem lower_rate {n : ℕ} {A : Field} (hA : Datum A)
    (hp : ∀ z : Point, 1 / (2:ℝ)^n ≤ z.1 → z.1 ≤ 1 →
      1 / (2:ℝ)^n ≤ z.2 → z.2 ≤ 1 → A z = 1) :
    gain / 2 * (n:ℝ)^2 ≤ -(fderiv ℝ (vel A) 0 (1,0)).1 := by
  have hv : Velocity single A (vel A) := hA.1.single_convolution
  refine le_trans ?_ (consecutive_square_bound hv hA.1 hA.2.2.2.1 n 1 ?_)
  · linarith only [mul_nonneg gain_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  intro j hj
  have h : EqOn (plateauField n) A (square j) := by
    intro z hz
    have hl : 1 / (2:ℝ)^n ≤ width j := by
      rw [← one_pow n,← div_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hu : 2 * width j ≤ 1 := by linarith only [width_le_half j]
    rw [plateau_square hj hz, hp z (hl.trans hz.1.1.le) (hz.1.2.le.trans hu)
      (hl.trans hz.2.1.le) (hz.2.2.le.trans hu)]
  suffices content (plateauField n) j = content A j from (plateau_content n j hj).symm.le.trans this.le
  rw [content, content,setIntegral_congr_fun (show MeasurableSet (square j) from box_meas _ _) h]

private theorem extract {M H a b : ℝ} (hH : 1 ≤ H)
    (h : ∀ δ : ℝ, 0 < δ → ∃ A : Field, Control A (M/2) H δ ∧
       -(fderiv ℝ (vel A) 0 (1,0)).1 ∈ Icc a b) :
    ∃ d ∈ Icc a b, Available M d := by
  choose A hA hr using fun j : ℕ => h (1 / (j+1)) (by positivity)
  obtain ⟨d,hd,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hr
  have hv : Tendsto (fun j : ℕ => 1 / ((φ j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨d,hd,H,hH,?_⟩
  intro δ hδ
  obtain ⟨j,hj,hd'⟩ := ((hv.eventually (gt_mem_nhds hδ)).and
    (Metric.tendsto_nhds.mp hl δ hδ)).exists
  rw [Real.dist_eq] at hd'
  obtain ⟨⟨ha,hk,he⟩,hg,hp⟩ := hA (φ j)
  exact ⟨_,⟨⟨ha,hk,fun x => (he x).trans hj.le⟩,hg,
    fun x y => (hp x y).trans (mul_le_mul_of_nonneg_right hj.le (norm_nonneg _))⟩,hd'.le⟩

theorem select (h : Backgrounds) :
    ∃ c C M₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ exp 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∃ d ∈ Icc (c * log M ^ 2) (C * log M ^ 2), Available M d := by
  obtain ⟨B,hB,hw⟩ := h
  obtain ⟨C,hC,hu⟩ := upper_rate
  let A := log (8*B) + log 4
  have hg := gain_pos
  have hB' := zero_lt_one.trans_le hB
  have hh := log_nonneg (by linarith : 1 ≤ 8*B)
  have hA : 0 < A := add_pos_of_nonneg_of_pos hh (log_pos (by norm_num))
  refine ⟨gain / 2 / A^2,C,max (exp 1) (8*B),by positivity,hC,le_max_left _ _,?_⟩
  intro M hM
  obtain ⟨he,hM'⟩ := max_le_iff.mp hM
  have hp := (exp_pos _).trans_le he
  have h4 : 4 ≤ M/(2*B) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (by linarith : 1 ≤ M/(2*B)) (by norm_num : (1:ℝ) < 4)
  have hn1 : (1:ℝ) ≤ n := by
    cases n with
    | zero => norm_num at hn'; linarith
    | succ n => simp
  have hx : B * (2:ℝ)^(2*n) ≤ M/2 := by
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*B)).mp hn]
  have hlog : log M ≤ A * n := by
    have ha : M ≤ 8 * B * (4:ℝ)^n := by
      rw [pow_succ] at hn'
      linarith only [(div_lt_iff₀ (by positivity : 0 < 2*B)).mp hn']
    refine (log_le_log hp ha).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    unfold A
    nlinarith only [mul_le_mul_of_nonneg_left hn1 hh]
  have hrate : gain / 2 / A^2 * log M ^ 2 ≤ gain / 2 * (n:ℝ)^2 := by
    have hsq := pow_le_pow_left₀ (log_nonneg ((one_le_exp zero_le_one).trans he)) hlog 2
    refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ gain/2/A^2)).trans_eq ?_
    field_simp
  obtain ⟨H,hH,ha⟩ := hw n
  apply extract hH
  intro δ hδ
  obtain ⟨f,⟨⟨hf,hf',hr⟩,hj,hk⟩,hplat⟩ := ha δ hδ
  exact ⟨f,⟨⟨hf,hf'.trans hx,hr⟩,hj,hk⟩,hrate.trans (lower_rate hf hplat),
    hu he hf (hf'.trans hx)⟩

end LogEuler.Plane.Precision
