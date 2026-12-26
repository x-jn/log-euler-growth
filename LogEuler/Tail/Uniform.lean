/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Average
public import LogEuler.Tail.Fixed
public import LogEuler.Local.SmoothLimit
public import LogEuler.Local.Volterra

/-! The same rescaled interval works for every positive derivative order. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Picard.Tail

variable {K : Kernel} {f : Field} {τ M : ℝ}

theorem iter_smooth (h : Admissible K f τ M) (n : ℕ) : Smooth (iter K f τ n) := by
  induction n with
  | zero =>
    exact ⟨iter_cts h 0, fun _ _ => contDiffOn_snd, fun _ hk =>
      ⟨1, zero_le_one, fun _ _ p _ => space_norm p hk⟩⟩
  | succ n ih =>
    have cp := iter_close h n
    refine ⟨iter_cts h (n+1), fun r hr => ?_, fun k hk => ?_⟩
    · exact contDiffOn_snd.sub ((contDiffOn_const.mul contDiffOn_fst).smul
        (average_estimate h ih cp hr).1)
    · obtain ⟨A, hA, ha⟩ := density_norm ih cp h.2.1 k
      obtain ⟨B, hB, hb⟩ := density_norm ih cp h.2.1 (k-1)
      have hτ := h.2.2.1
      have hM := h.2.2.2.1
      refine ⟨1 + (τ * 1 * (A*M) + k * τ * (B*M)), by positivity, fun r hr p hp => ?_⟩
      refine (step_norm (average_estimate h ih cp hr).1 hτ.le hp hk).trans ?_
      have htop := average_constant h ih cp hr k hp (zero_le_one.trans hA)
        (fun a h' z => ha a h' z p hp)
      have hlow := average_constant h ih cp hr (k-1) hp (zero_le_one.trans hB)
        (fun a h' z => hb a h' z p hp)
      have ht : |p.1| ≤ 1 := (abs_lt.mpr hp.1).le
      gcongr

private theorem algebra_step {k A B τ M s I : ℝ}
    (hk : 0 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hI : 0 ≤ I) :
    1 + (τ*s*(2*A*I*M) + k*τ*(B*M)) ≤
      (1 + k*τ*(B*M) + τ*(2*A*M)) * (1 + s * I) := by
  linarith only [mul_nonneg hs hI, mul_nonneg (mul_nonneg (mul_nonneg hk hτ)
    (mul_nonneg hB hM)) (mul_nonneg hs hI),
    mul_nonneg hτ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hA) hM)]

theorem uniform_top (h : Admissible K f τ M) {k : ℕ} (hk : 2 ≤ k)
    {L : ℝ} (hL : 1 ≤ L)
    (lower : ∀ n, ∀ i : ℕ, 1 ≤ i → i < k → ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ i (iter K f τ n r) p‖ ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ k (iter K f τ n r) p‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := density_norm_top h.2.1 hk hL
  obtain ⟨B, hB, hb⟩ := density_norm_uniform h.2.1 (k-1) hL
  have hτ := h.2.2.1
  have hM := h.2.2.2.1
  let C := 1 + k*τ*(B*M) + τ*(2*A*M)
  have hC : 1 ≤ C := (le_add_of_nonneg_right (by positivity : 0 ≤ k*τ*(B*M))).trans
    (le_add_of_nonneg_right (by positivity))
  apply volterra_bound (Y := fun n r p => ‖iteratedFDeriv ℝ k (iter K f τ n r) p‖) hC
    (fun _ _ _ _ _ => norm_nonneg _) (fun _ _ p _ => (space_norm p (by omega)).trans hC)
  intro n r p b D E hr hp h1 hD hE hn
  let W := fun a => Majorant b D E a p.1 + Majorant b D E 0 (a*p.1)
  have hW : Continuous W := by unfold W Majorant; fun_prop
  have h0 := zero_le_one.trans h1
  have hpos (a : ℝ) : 0 ≤ W a :=
    add_nonneg (majorant_nonneg h0 _ _ _ _) (majorant_nonneg h0 _ _ _ _)
  have hs := iter_smooth h n
  have cp := iter_close h n
  have hprev := hb _ hs cp (fun i hi hi' => lower n i hi (by omega))
  have hlow := average_constant h hs cp hr (k-1) hp (zero_le_one.trans hB)
    (fun a ha' z => hprev a ha' z p hp)
  have htop : ‖iteratedFDeriv ℝ k (average K f (iter K f τ n) r) p‖ ≤
      2*A*(∫ a in Icc r 1, W a)*M := by
    rw [← integral_const_mul]
    refine (average_estimate h hs cp hr).2 k p hp _ (continuous_const.mul hW)
      (fun a _ => mul_nonneg (by positivity) (hpos a)) ?_
    intro a hu z
    refine (ha _ hs cp (lower n) a hu z p hp).trans ?_
    rw [mul_right_comm A (weight _), mul_comm (2:ℝ), mul_assoc A 2]
    apply mul_le_mul_of_nonneg_right _ (weight_pos _).le
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
    have he := hn a hu p hp
    have he' := hn 0 zero_mem (inner (iter K f τ n) a z p) (tube_mul hu hp _)
    have hge := h1.trans (le_majorant h0 hD.le hE.le hu p.1)
    change _ ≤ Majorant b D E 0 (a * p.1) at he'
    unfold W
    linarith only [he, he', hge, majorant_nonneg h0 D E 0 (a*p.1)]
  have hI : 0 ≤ ∫ a in Icc r 1, W a := integral_nonneg hpos
  refine (step_norm (average_estimate h hs cp hr).1 hτ.le hp (by omega : 1 ≤ k)).trans ?_
  refine le_trans ?_ (algebra_step (Nat.cast_nonneg k) (zero_le_one.trans hA)
    (zero_le_one.trans hB) hτ.le (zero_le_one.trans hM) (abs_nonneg _) hI)
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left htop (by positivity))
    (mul_le_mul_of_nonneg_left hlow (by positivity)))

theorem uniform_through (h : Admissible K f τ M) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ r ∈ unit, ∀ p ∈ tube,
      ‖iteratedFDeriv ℝ i (iter K f τ n r) p‖ ≤ C := by
  induction k with
  | zero => exact ⟨1, le_rfl, fun _ _ hi hi' => by omega⟩
  | succ k ih =>
    obtain ⟨L, hL, hl⟩ := ih
    obtain heq | h' := Nat.eq_zero_or_pos k
    · subst k
      refine ⟨2, by norm_num, fun n i hi hi' r hr p hp => ?_⟩
      have : i = 1 := by omega
      subst i
      exact control_norm (iter_control h n) hr hp
    obtain ⟨C,hC,hc⟩ := uniform_top h (by omega : 2 ≤ k+1) hL
      (fun n i hi hi' => hl n i hi (by omega))
    refine ⟨max L C, hL.trans (le_max_left _ _), fun n i hi hi' r hr p hp => ?_⟩
    by_cases htop : i = k+1
    · subst i
      exact (hc n r hr p hp).trans (le_max_right _ _)
    · exact (hl n i hi (by omega) r hr p hp).trans (le_max_left _ _)

theorem smooth_fixed (h : Admissible K f τ M) :
    ∃ P : Map, Smooth P ∧ Control P ∧ Fixed K f τ P ∧
      Close P := by
  obtain ⟨P,hc,hl,hf,hb,ht⟩ := fixed_exists h
  refine ⟨P, smooth_limit (iter_smooth h) hc ht ?_, hl, hf, hb⟩
  intro k hk
  obtain ⟨C, hC, hb'⟩ := uniform_through h k
  exact ⟨C,zero_le_one.trans hC,fun n => hb' n k hk le_rfl⟩

end LogEuler.Plane.Picard.Tail
