/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.DyadicLife
public import LogEuler.AxisGrowth
public import LogEuler.StrainWindow
public import LogEuler.Supply

/-! Finite-time amplification from compactly supported smooth plateau data.
The data depend on the number of active scales. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane

/-- Width of the ball visible to the transported particle. -/
def visibleRadius (m n : ℕ) : ℝ := 2^n / 2^(4*m)

theorem visibility_product (m n : ℕ) :
    (2:ℝ)^(4*m+2*n) * visibleRadius m n = 2^(3*n) := by
  rw [visibleRadius, pow_add, ← mul_div_assoc, mul_assoc, ← pow_add,
    mul_div_cancel_left₀ _ (by positivity)]
  congr 1
  omega

theorem strain_loss (m n : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    strainConst * (1 + log ((2:ℝ)^(4*m+2*n))) *
      (1 + log ((2:ℝ)^(4*m+2*n) * visibleRadius m n)) ≤
        28 * strainConst * m * n := by
  rw [visibility_product, log_pow, log_pow]
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  have aux (j : ℕ) : 1 + j * log 2 ≤ (1:ℝ) + j :=
    add_le_add le_rfl ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (mul_one _))
  have hac : 1 + ((4*m+2*n : ℕ):ℝ) * log 2 ≤ 7 * (m:ℝ) :=
    (aux _).trans (by push_cast; linarith)
  have hbc : 1 + ((3*n : ℕ):ℝ) * log 2 ≤ 4 * (n:ℝ) :=
    (aux _).trans (by push_cast; linarith)
  have hc := strainConst_pos
  have hL : 0 < log 2 := log_pos (by norm_num)
  refine le_trans ?_ (show strainConst * (7*m) * (4*n) = 28 * strainConst * m * n
    by ring).le
  gcongr

def growthRate (m : ℕ) : ℝ := gain * m^2 / 2

theorem sustained_strain {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (hgap : 56 * strainConst * n ≤ gain * m)
    {θ : History} {u : ℝ → Point → Point}
    (h : Closed single (plateauField (4*m)) (growthTime m n) θ u)
    (hs : ∀ t ∈ Icc 0 (growthTime m n), slope (θ t) ≤ 2^(4*m+2*n))
    (hu : ∀ t ∈ Icc 0 (growthTime m n), ∀ x y, ‖u t x - u t y‖ ≤ growthL m * ‖x-y‖)
    (t : ℝ) (ht : t ∈ Icc 0 (growthTime m n)) (x : Point) (hx : ‖x‖ ≤ visibleRadius m n) :
    growthRate m ≤ -(fderiv ℝ (u t) x (1,0)).1 := by
  have h₀ := h.plateau_center (growthL_pos (hn.trans hm)).le hu
    (growth_exp (hn.trans hm) n).le ht m hm (by omega)
  have hg := h.rapid_at ht
  have hv := (h.2.2.2.2.2 t ht).2.1
  have hM := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 4*m+2*n)
  have hr : 0 < visibleRadius m n := by unfold visibleRadius; positivity
  have hMR : 1 ≤ (2:ℝ)^(4*m+2*n) * visibleRadius m n := by
    rw [visibility_product]
    exact one_le_pow₀ (by norm_num)
  have hA := (h.bound_iff ht zero_le_one).mpr (plateau_abs (4*m))
  have he := (hv.strain_window hg hM hr hMR hA (fun z =>
    (hg.le_slope z).trans (hs t ht)) hx).trans (strain_loss m n hn hm)
  have hB := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg m)
  unfold growthRate
  linarith only [h₀,hB,(abs_le.mp he).1]

/-- Growth holds while the solution remains smooth on the whole interval. -/
theorem dyadic_growth {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (hgap : 56 * strainConst * n ≤ gain * m)
    (h1 : slope (plateauField (4*m)) ≤ (2:ℝ)^(4*m+n)) :
    ∃ θ u, Closed single (plateauField (4*m)) (growthTime m n) θ u ∧
      (∀ t ∈ Icc 0 (growthTime m n), slope (θ t) ≤ 2^(4*m+2*n)) ∧
      (∀ t ∈ Icc 0 (growthTime m n), ∀ x : Point, ‖x‖ ≤ visibleRadius m n →
        growthRate m ≤ -(fderiv ℝ (u t) x (1,0)).1) ∧
      (2:ℝ)^(4*m) * exp (growthRate m * growthTime m n) ≤ slope (θ (growthTime m n)) := by
  obtain ⟨θ,u,h,hs,hu⟩ := dyadic_control hn hm (plateau_rapid _) (plateau_abs _) h1
  have hd := sustained_strain hn hm hgap h hs hu
  exact ⟨θ,u,h,hs,hd,h.marker_growth (growthL_pos (hn.trans hm)).le hu
    (growth_exp (hn.trans hm) n).le hd⟩

def exponentGain : ℝ := gain * log 2 / (98 * logConst)

theorem exponentGain_pos : 0 < exponentGain :=
  div_pos (mul_pos gain_pos (log_pos (by norm_num))) (mul_pos (by norm_num) logConst_pos)

theorem growth_identity {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    growthRate m * growthTime m n = exponentGain * n := by
  have h' := logConst_pos
  have hm' : 0 < (m:ℝ) := by positivity
  unfold growthRate growthTime growthL exponentGain
  field_simp
  ring

end LogEuler.Plane
