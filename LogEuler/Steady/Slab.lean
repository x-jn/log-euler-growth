/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Core
public import LogEuler.Stability.Slab
public import LogEuler.Stability.Small
public import LogEuler.Local.Existence

/-! Uniform stability of compact approximate equilibria on a prescribed slab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

theorem one_eq : logPower 1 = single := by ext r; exact rpow_one _

theorem single_estimate : LipEstimate single (logScale 1) :=
  one_eq ▸ logPower_estimate zero_lt_one

theorem single_small : LipSmall single := one_eq ▸ log_lip_small zero_lt_one

theorem single_modulus : UniformStrain single := one_eq ▸ log_uniform_strain zero_lt_one

theorem shadow_of_comparison
    (hc : ∀ S K ε : ℝ, 0 < S → 1 ≤ K → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {A f : Field} {θ : History} {u : ℝ → Point → Point} {T : ℝ},
        Flat A K δ → Datum f → (∀ x, |f x - A x| ≤ δ) → Closed single f T θ u →
          T ≤ S → ∀ t ∈ Icc 0 T, ∀ x, |θ t x - A x| ≤ ε) : Shadow := by
  have hl : Local single ∧ Continues single := one_eq ▸ logPower_theory zero_lt_one
  obtain ⟨Z,_,hLip⟩ := single_estimate
  intro S K ε hs hk he
  let L := |Z * 1 * logScale 1 (1 + log K)|
  have hL : 0 ≤ L := abs_nonneg _
  have hk₀ := zero_lt_one.trans_le hk
  let D := 1 + K * exp ((1+L)*S)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD' : K * exp ((1+L)*S) < D := lt_add_of_pos_left _ zero_lt_one
  obtain ⟨a,ha,hsmall⟩ := single_small (D+K) 1 (hD.trans
    (le_add_of_nonneg_right hk₀.le)) zero_lt_one
  obtain ⟨δ,hδ,hcomp⟩ := hc S K (min a ε) hs hk (lt_min ha he)
  refine ⟨δ,D,hδ,hD,?_⟩
  intro A f hA hf hkf hδf
  have hr := hA.1.1
  have hvel : Velocity single A (vel A) := hr.single_convolution
  have hgrad (x) := (hr.le_slope x).trans hA.2.1
  have hbase (x y : Point) : ‖vel A x - vel A y‖ ≤ L * ‖x-y‖ :=
    (hLip hvel hr 1 K zero_lt_one hk hA.1.2.2.2.2.1 (by rw [one_mul]; exact hgrad) x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hcap {T : ℝ} {θ : History} {u : ℝ → Point → Point}
      (h : Closed single f T θ u) (hTS : T ≤ S) : ∀ t ∈ Icc 0 T, slope (θ t) ≤ D := by
    apply slope_barrier h hTS hk hkf (add_nonneg zero_le_one hL) hD'
    intro t ht hb x y
    have hdiff := hsmall ((h.2.2.2.2.2 t ht).2.1.sub hvel)
      ((h.rapid_at ht).sub hr)
      (fun z => (hcomp hA hf hδf h hTS t ht z).trans (min_le_left _ _))
      (sub_slope_bound (h.rapid_at ht) hr hb hgrad) x y
    rw [add_mul, show u t x - u t y =
      ((u t x - vel A x) - (u t y - vel A y)) + (vel A x - vel A y) by abel]
    exact (norm_add_le _ _).trans (add_le_add hdiff (hbase x y))
  obtain ⟨θ,u,h⟩ := exists_closed_of_cap hl.1 hl.2 hf.1 hs hcap
  exact ⟨θ,u,h,fun t ht => ⟨hcap h le_rfl t ht,fun x =>
    (hcomp hA hf hδf h le_rfl t ht x).trans (min_le_right _ _)⟩⟩

end LogEuler.Plane.Steady
