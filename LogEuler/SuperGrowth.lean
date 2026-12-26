/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Records
public import LogEuler.MarkerIntegral

/-! An unconditional superpolynomial amplification result for smooth
solutions of the exact planar single-log equation, allowing the initial
higher derivatives to vary. -/
@[expose] public section
noncomputable section
open Set Real
namespace LogEuler.Plane
namespace Fine

theorem growth {n J : ℕ} {T : ℝ} (hn : 1 ≤ n) (hj : outer n ≤ J)
    (he : strainConst * (1 + log (cap n horizon)) ≤ rate n)
    (hc : exp (3*rate n*horizon) * (1/(2:ℝ)^J) < 1 / cap n horizon)
    (hT : 0 < T) (ht : T ≤ horizon) :
    GrowthAt single (finePlateau (outer n) J) T (cap n T) := by
  have hp := rate_pos hn
  have hw := (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ 3*rate n))) (by positivity : 0 ≤ 1/(2:ℝ)^J)).trans_lt hc
  have ha : Continues single := by
    intro f T θ u h hs B hb
    exact continuation_single h hs hb
  apply growth_of_bounded local_single ha (fine_rapid _ _) hT (cap_mono hn ht)
  intro θ u h hb
  have hh := window h hn hj he hb
  have hm : base n * (1/(2:ℝ)^J) ≤ finePlateau (outer n) J (1/2^J,1/2^J) := by
    rw [← mul_div_assoc, mul_one]
    exact fine_marker hj
  exact h.trace_growth_integral (fine_odd _ _) (by positivity)
    (zero_le_one.trans (base_ge n)) hm (control_nn n) (fun t hr => (hh t hr).1)
      hp hw (fun _ hr => sustained h hn hj ht hr) (fun t hr => (hh t hr).2)

theorem common_family :
    ∃ K n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, outer n ≤ K*n^2 ∧
      ∀ T ∈ Ioc 0 horizon,
        GrowthAt single (finePlateau (outer n) (K*n^2)) T (cap n T) := by
  obtain ⟨K,hK⟩ := choose_core
  obtain ⟨n₀,hn₀,hs⟩ := scales
  refine ⟨K,n₀,hn₀,fun n hn => ?_⟩
  have hn' := hn₀.trans hn
  obtain ⟨hj,hc⟩ := hK n hn'
  exact ⟨hj,fun T ht => growth hn' hj (hs n hn) hc ht.1 ht.2⟩

end Fine
end LogEuler.Plane
