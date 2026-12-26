/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Particle

/-! A scale-by-scale obstruction with no upper bound on the breakdown rate. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

/-- The reserve term controls large depths even when the available time is very short. -/
def budgetValue (n : ℕ) (c T s H : ℝ) : ℝ :=
  (T - s) * H ^ (n+2) + c * H ^ (n+1)

/-- A positive budget increment forces a large tangential difference at the
current particle radius. The comparison endpoint T may equal the last observation. -/
def Crossing (m : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {t : ℝ} {θ : History} {u : ℝ → Point → Point},
    Closed m f t θ u → OddOdd f → (∀ z, |f z| ≤ A) →
    ∀ {X : ℝ → Point}, Characteristic u t X →
    (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2) →
    ∀ {a T : ℝ}, 0 ≤ a → a < t → t ≤ T → T-a ≤ c →
    budgetValue n c T a (depth (X a)) < budgetValue n c T t (depth (X t)) →
    ∃ s ∈ Ioo a t, ¬Probe (θ s) (X s) (exp (c / (T-s)))

theorem automatic {x : Point} (hx : 0 < x.1) (hy : 0 < x.2) (f : Field) :
    Probe f x (exp (depth x)) := by
  have hx' := log_le_log hx (show x.1 ≤ 1 + x.1 by linarith)
  have hy' := log_le_log hy (show x.2 ≤ 1 + x.2 by linarith)
  have hx₀ := log_nonneg (show 1 ≤ 1 + x.1 by linarith)
  have hy₀ := log_nonneg (show 1 ≤ 1 + x.2 by linarith)
  have h1 : x.1 ≤ x.2 * exp (depth x) := by
    rw [mul_comm,← div_le_iff₀ hy, ← log_le_iff_le_exp (div_pos hx hy), log_div hx.ne' hy.ne']
    simp only [depth, Nat.cast_ofNat]
    linarith
  have h2 : x.2 ≤ x.1 * exp (depth x) := by
    rw [mul_comm,← div_le_iff₀ hx, ← log_le_iff_le_exp (div_pos hy hx), log_div hy.ne' hx.ne']
    simp only [depth, Nat.cast_ofNat]
    linarith
  exact ⟨fun he => (h1.not_gt he).elim,fun he => (h2.not_gt he).elim⟩

def coefficient (A : ℝ) (n : ℕ) := ((cost * A) * (2 * (n:ℝ) + 3))⁻¹

theorem coefficient_pos {A : ℝ} (hA : 1 ≤ A) (n : ℕ) : 0 < coefficient A n := by
  have hc := cost_pos
  have ha := zero_lt_one.trans_le hA
  unfold coefficient
  positivity

private theorem scalar {A H D R : ℝ} (n : ℕ) (hA : 1 ≤ A) (hH : 0 < H)
    (hR : 0 < R) (h₀ : D ≤ cost * A * H * H)
    (h₁ : D ≤ cost * A * (coefficient A n / R) * H) :
    -H^(n+2) + R * ((n+2:ℝ) * H^(n+1) * D) +
      coefficient A n * ((n+1:ℝ) * H^n * D) ≤ 0 := by
  have ha := zero_lt_one.trans_le hA
  have hh := cost_pos
  have hc := coefficient_pos hA n
  have hg : (cost*A) * (2*(n:ℝ)+3) * coefficient A n = 1 :=
    mul_inv_cancel₀ (by positivity)
  have hv : R * D ≤ cost*A*coefficient A n*H := by
    calc
      R * D ≤ R * (cost*A*(coefficient A n / R)*H) := mul_le_mul_of_nonneg_left h₁ hR.le
      _ = _ := by field_simp
  have e1 := mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ (n+2:ℝ) * H^(n+1))
  have e2 := mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ coefficient A n * ((n+1:ℝ) * H^n))
  have e3 := congrArg (fun v => v * H^(n+2)) hg
  simp only [pow_succ] at e1 e3 ⊢
  linarith only [e1,e2,e3]

theorem scalar_cross {H D : ℝ → ℝ} {t a T A : ℝ} {n : ℕ} (hA : 1 ≤ A)
    (ha : a < t) (ht : t ≤ T)
    (hc : ContinuousOn H (Icc a t)) (hp : ∀ s ∈ Ioo a t, 0 < H s)
    (hd : ∀ s ∈ Ioo a t, HasDerivAt H (D s) s)
    (h₀ : ∀ s ∈ Ioo a t, D s ≤ cost * A * H s * H s)
    (h₁ : ∀ s ∈ Ioo a t, D s ≤ cost * A * (coefficient A n / (T-s)) * H s) :
    budgetValue n (coefficient A n) T t (H t) ≤
      budgetValue n (coefficient A n) T a (H a) := by
  let Y (s : ℝ) := budgetValue n (coefficient A n) T s (H s)
  let d (s : ℝ) := -(H s)^(n+2) + (T-s) * ((n+2:ℝ) * (H s)^(n+1) * D s) +
    coefficient A n * ((n+1:ℝ) * (H s)^n * D s)
  have hy : ContinuousOn Y (Icc a t) :=
    ((continuousOn_const.sub continuousOn_id).mul (hc.pow _)).add (continuousOn_const.mul (hc.pow _))
  have hd' (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt Y (d s) s := by
    have j := hd s hs
    apply ((((hasDerivAt_id' s).const_sub T).mul (j.pow (n+2))).add
      ((j.pow (n+1)).const_mul (coefficient A n))).congr_deriv
    simp [d, Nat.cast_add, mul_comm]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope Y d ha hy hd'
  have hl : d s ≤ 0 := scalar n hA (hp s hs) (sub_pos.mpr (hs.2.trans_le ht)) (h₀ s hs) (h₁ s hs)
  rw [he, div_le_iff₀ (sub_pos.mpr ha),zero_mul,sub_nonpos] at hl
  exact hl

end LogEuler.Plane.Feed
