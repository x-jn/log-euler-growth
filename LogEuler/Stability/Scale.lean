/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Stability.Core

/-! Translating persistence throughout a slab into growth measured against
the actual initial gradient. The fine marker is chosen after the coarse
slab, and before any observation time in that slab. -/
@[expose] public section
noncomputable section
open Real Set Filter
namespace LogEuler.Plane

/-- A uniform positive lifespan along any unbounded subsequence of coarse
plateaux suffices. No regularity assumption on other data enters this step. -/
theorem BlockPersistence.sustains_of_profile {m P : ℝ → ℝ} (h : BlockPersistence m)
    (hs : ∃ T : ℝ, 0 < T ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ θ u,
      Closed m (plateauField (Fine.outer n)) T θ u)
    (Q : ℝ → ℝ) (hP : ∀ L, 1 ≤ L → P L = L * Q L)
    (hQ : ∀ L, 1 ≤ L → 0 < Q L)
    (hm : ∀ a b, 1 ≤ a → a ≤ b → Q a ≤ Q b)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → Q (a*b) ≤ Q a * Q b)
    (hdy : ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 1 ≤ n → d * Q n ≤ m (2^n)) :
    Sustains m P := by
  obtain ⟨T,hT,hcoarse⟩ := hs
  obtain ⟨c,τ,hc,hτ,hev⟩ := h
  obtain ⟨d,hd,hdn⟩ := hdy
  obtain ⟨C,hC,hbound⟩ := fine_slope_upper
  let A := log C + 7
  have hA : 1 ≤ A := by unfold A; linarith [log_nonneg hC]
  have hA' := zero_lt_one.trans_le hA
  have hQA := hQ A hA
  have ht : 0 < min τ T := lt_min hτ hT
  refine ⟨c*d/(A*Q A),C,min τ T,by positivity,hC,ht,fun B => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hev.and ((eventually_ge_atTop 1).and
    (Fine.base_tendsto.eventually (eventually_gt_atTop (max B (exp 1))))))
  obtain ⟨n,hn,θ,u,hθ⟩ := hcoarse N
  obtain ⟨hpersist,hn',hb⟩ := hN n hn
  have hJev := hpersist (min τ T) ⟨ht,min_le_left _ _⟩
    ⟨θ,u,hθ.restrict ht (min_le_right _ _)⟩
  obtain ⟨J,⟨η,v,hη,hw⟩,hJ⟩ := (hJev.and (eventually_ge_atTop (Fine.outer n))).exists
  let f := finePlateau (Fine.outer n) J
  have hl : Fine.base n ≤ slope f := fine_slope_lower hJ
  have hu : slope f ≤ C * Fine.base n := hbound _ _ hJ
  have hB := hb.trans_le hl
  have hM := (zero_lt_one.trans_le (Fine.base_ge n)).trans_le hl
  have hL : 1 ≤ log (slope f) :=
    ((lt_log_iff_exp_lt hM).mpr ((le_max_right _ _).trans_lt hB)).le
  have hU : log (slope f) ≤ A * n := Fine.log_slope_bound hn' hC hl hu
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hscale : P (log (slope f)) ≤ (A * Q A) * (n * Q n) := by
    rw [hP _ hL]
    refine (mul_le_mul hU ((hm _ _ hL hU).trans (hmul _ _ hA hn1))
      (hQ _ hL).le (by positivity)).trans_eq ?_
    ring
  have he : c*d/(A*Q A) * P (log (slope f)) ≤ c * n * m (2^n) := by
    calc
      _ ≤ c*d/(A*Q A) * ((A * Q A) * (n * Q n)) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = c * n * (d * Q n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdn n hn') (by positivity)
  have hpre : slope f / C ≤ Fine.base n :=
    (div_le_iff₀ (zero_lt_one.trans_le hC)).mpr (hu.trans_eq (mul_comm _ _))
  refine ⟨f,η,v,⟨fine_rapid _ _,fine_compact _ _,fine_support _ _,fine_odd _ _,
    fine_agrees hJ,fine_abs hJ,fine_one _ _⟩,hB,hη,fun t ht' => ?_⟩
  exact (mul_le_mul hpre (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht'.1))
    (exp_pos _).le (zero_le_one.trans (Fine.base_ge n))).trans (hw t ht')

theorem BlockPersistence.log_sustains_of_slabs {p : ℝ} (h : BlockPersistence (logPower p))
    (hs : ∃ T : ℝ, 0 < T ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ θ u,
      Closed (logPower p) (plateauField (Fine.outer n)) T θ u)
    (hp : 0 < p) : Sustains (logPower p) (logScale p) := by
  refine h.sustains_of_profile hs (fun x => x^p) ?_ ?_ ?_ ?_ (Higher.log_slow_lower hp)
  · intro x hx
    rw [logScale, rpow_add (zero_lt_one.trans_le hx), rpow_one]
  · exact fun _ hx => rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  · exact fun _ _ ha hab => rpow_le_rpow (zero_le_one.trans ha) hab hp.le
  · exact fun _ _ ha hb => (mul_rpow (zero_le_one.trans ha) (zero_le_one.trans hb)).le

theorem BlockPersistence.double_sustains_of_slabs {p : ℝ} (h : BlockPersistence (doublePower p))
    (hs : ∃ T : ℝ, 0 < T ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ θ u,
      Closed (doublePower p) (plateauField (Fine.outer n)) T θ u)
    (hp : 0 < p) : Sustains (doublePower p) (Higher.doubleLevel p) := by
  refine h.sustains_of_profile hs (fun x => (1 + log x)^p) (fun _ _ => rfl) ?_ ?_ ?_
    (Higher.double_slow_lower hp)
  · exact fun _ hx => rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hx)) _
  · intro a b ha hab
    exact rpow_le_rpow (add_nonneg zero_le_one (log_nonneg ha))
      (add_le_add_right (log_le_log (zero_lt_one.trans_le ha) hab) _) hp.le
  · intro a b ha hb
    have ha' := log_nonneg ha
    have hb' := log_nonneg hb
    rw [log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne',
      ← mul_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith [mul_nonneg ha' hb']) hp.le

private theorem regular_coarse {m : ℝ → ℝ} (hr : Regular m) :
    ∃ T : ℝ, 0 < T ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ θ u,
      Closed m (plateauField (Fine.outer n)) T θ u := by
  refine ⟨1,zero_lt_one,fun N => ?_⟩
  obtain ⟨θ,u,h⟩ := hr _ (plateau_rapid (Fine.outer N))
  exact ⟨N,le_rfl,θ,u,h 1 zero_lt_one⟩

theorem BlockPersistence.log_sustains {p : ℝ} (h : BlockPersistence (logPower p))
    (hr : Regular (logPower p)) (hp : 0 < p) : Sustains (logPower p) (logScale p) :=
  h.log_sustains_of_slabs (regular_coarse hr) hp

theorem BlockPersistence.double_sustains {p : ℝ} (h : BlockPersistence (doublePower p))
    (hr : Regular (doublePower p)) (hp : 0 < p) : Sustains (doublePower p) (Higher.doubleLevel p) :=
  h.double_sustains_of_slabs (regular_coarse hr) hp

/-- Failure of the compactly supported coarse plateaux at times tending
to zero. The quantifier covers every sufficiently large block index. -/
def Fine.CoarseBreakdown (m : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let f := plateauField (Fine.outer n)
    UnitDatum f ∧ ∃ T ∈ Ioo (0:ℝ) ε, ∃ θ u,
      (∀ S ∈ Ioo 0 T, Closed m f S θ u) ∧
      (¬ ∃ η v, Closed m f T η v) ∧
      ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ x, M < ‖fderiv ℝ (θ t) x‖

theorem Fine.CoarseBreakdown.breakdown {m : ℝ → ℝ} (h : Fine.CoarseBreakdown m) :
    Breakdown m := by
  obtain ⟨n,hf,T,hT,θ,u,hs,he,hb⟩ := (h 1 zero_lt_one).exists
  exact ⟨plateauField (Fine.outer n),hf.1,T,hT.1,θ,u,hs,he,hb⟩

private theorem coarse_alternative {m : ℝ → ℝ} (h : Local m ∧ Continues m) :
    (∃ T : ℝ, 0 < T ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ θ u,
      Closed m (plateauField (Fine.outer n)) T θ u) ∨ Fine.CoarseBreakdown m := by
  apply or_iff_not_imp_left.mpr
  intro hs ε hε
  have ht : 0 < ε/2 := by positivity
  have he : ∃ N : ℕ, ∀ n ≥ N, ¬∃ θ u, Closed m (plateauField (Fine.outer n)) (ε/2) θ u := by
    by_contra! hp
    exact hs ⟨ε/2,ht,hp⟩
  obtain ⟨N,hN⟩ := he
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : ¬∃ θ u, ∀ S : ℝ, 0 < S → Closed m (plateauField (Fine.outer n)) S θ u := by
    rintro ⟨θ,u,hθ⟩
    exact hN n hn ⟨θ,u,hθ _ ht⟩
  obtain ⟨T,hT,θ,u,hθ,hend,hb⟩ := Continues.maximal h.2 h.1 (plateau_rapid _) hn'
  have hupper : T ≤ ε/2 := le_of_not_gt fun h' => hN n hn ⟨θ,u,hθ _ ⟨ht,h'⟩⟩
  refine ⟨⟨plateau_rapid _,plateau_compact _,?_,plateau_odd _,plateau_agrees _,
    plateau_abs _,plateau_one _⟩,T,⟨hT,by linarith⟩,θ,u,hθ,hend,hb⟩
  simpa using plateau_support (Fine.outer n)

/-- This disjunction does not assume global regularity. -/
theorem BlockPersistence.log_sustains_or_coarse_breakdown {p : ℝ}
    (h : BlockPersistence (logPower p)) (hp : 0 < p) :
    Sustains (logPower p) (logScale p) ∨ Fine.CoarseBreakdown (logPower p) :=
  (coarse_alternative (logPower_theory hp)).imp_left (fun hs => h.log_sustains_of_slabs hs hp)

theorem BlockPersistence.double_sustains_or_coarse_breakdown {p : ℝ}
    (h : BlockPersistence (doublePower p)) (hp : 0 < p) :
    Sustains (doublePower p) (Higher.doubleLevel p) ∨ Fine.CoarseBreakdown (doublePower p) :=
  (coarse_alternative (doublePower_theory hp)).imp_left (fun hs => h.double_sustains_of_slabs hs hp)

end LogEuler.Plane
