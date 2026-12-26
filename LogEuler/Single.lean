/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Existence
public import LogEuler.Local.Continuation
public import LogEuler.Symmetry
public import LogEuler.Plateau

/-! Local well-posedness and the maximal interval for the exact single logarithm. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace LogEuler.Plane

theorem lifespan_single : Lifespan single :=
  ⟨max 1 (4 * √π), le_max_left _ _, fun _ hM _ => exist_single hM⟩

theorem local_single : Local single := lifespan_single.localTheory unique_single

/-- The continuation alternative. This statement selects neither global
smoothness nor the existence of a finite singular time. -/
theorem alternative_single : ¬ Regular single ↔ Breakdown single :=
  not_regular_iff_breakdown unique_single lifespan_single

theorem continuation_single {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
    (ht : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    {B : ℝ} (hb : ∀ r ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) :
    ∃ E > T, ∃ ψ w, Closed single f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r :=
  lifespan_single.continue_open unique_single ht hs hb

theorem plateau_odd (n : ℕ) : OddOdd (plateauField n) :=
  fun x y => ⟨plateau_odd_first n (x,y),plateau_odd_second n (x,y)⟩

theorem plateau_initial {T : ℝ} {θ : History} {u : ℝ → Point → Point} {n : ℕ}
    (h : Closed single (plateauField n) T θ u) : Velocity single (plateauField n) (u 0) := by
  simpa only [h.2.1] using (h.2.2.2.2.2 0 ⟨le_rfl,h.1.le⟩).2.1

theorem plateau_evolution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      ∃ T θ u, Closed single (plateauField n) T θ u ∧
        c * (1 + log (plateauGradient n)) ^ 2 ≤ -(fderiv ℝ (u 0) 0 (1, 0)).1 ∧
        ∀ t ∈ Icc 0 T, OddOdd (θ t) ∧ agrees (θ t) ∧ u t 0 = 0 ∧
          (∀ x, |θ t x| ≤ 1) ∧ ∀ N : ℕ,
          gain * (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * content (θ t) j) ≤
            -(fderiv ℝ (u t) 0 (1, 0)).1 := by
  obtain ⟨c,hc,hl⟩ := plateau_log_lower
  refine ⟨c,hc,fun n hn => ?_⟩
  obtain ⟨T,θ,u,h⟩ := local_single.2 _ (plateau_rapid n)
  obtain ⟨v,hv,hb⟩ := hl n hn
  rw [(plateau_velocity n).unique hv (plateau_initial h)] at hb
  refine ⟨T,θ,u,h,hb,fun t ht => ?_⟩
  obtain ⟨ho,ha,hz⟩ := h.symmetry unique_single (plateau_odd n) (plateau_agrees n) ht
  exact ⟨ho,ha,hz,(h.bound_iff ht zero_le_one).mpr (plateau_abs n), h.multiscale ht ha⟩

end LogEuler.Plane
