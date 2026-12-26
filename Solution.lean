/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff

namespace LogEuler.Plane.Verified

theorem amplification :
    ∃ c C τ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < τ ∧ ∀ B : ℝ, ∃ f : Field, UnitDatum f ∧
      B < slope f ∧ ∀ T ∈ Ioc 0 τ, GrowthAt single f T
        (slope f / C * exp (c * (log (slope f))^2 * T)) := super_amplification

theorem hitting_time :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 < p → ∀ B : ℝ, ∃ f T θ u,
      UnitDatum f ∧ max B 1 < slope f ∧ Closed single f T θ u ∧
      (p-1) / (2*(1+p)*(400 * exp 1)) ≤ T * log (slope f) ∧
      T * log (slope f) ≤ C*p ∧ slope (θ T) = slope f ^ p ∧
      ∀ t ∈ Ico 0 T, slope (θ t) < slope f ^ p := arbitrary_power

theorem power_records {p : ℝ} (hp : 0 < p) :
    Amplifies (logPower p) (logScale p) ∧ Amplifies (doublePower p) (Higher.doubleLevel p) := ⟨logPower_amplifies hp,doublePower_amplifies hp⟩

theorem power_passage {p : ℝ} (hp : 0 < p) :
    Passage (logPower p) (logScale p) ∧ Passage (doublePower p) (Higher.doubleLevel p) := ⟨logPower_passage hp,doublePower_passage hp⟩

theorem uniform_comparison {p : ℝ} (hp : 0 < p) :
    UniformComparison (logPower p) ∧ UniformComparison (doublePower p) := ⟨logPower_comparison hp, doublePower_comparison hp⟩

theorem stable_slab {p : ℝ} (hp : 0 < p) :
    StableSlab (logPower p) ∧ StableSlab (doublePower p) := ⟨logPower_stable hp, doublePower_stable hp⟩

theorem marker_persistence {p : ℝ} (hp : 0 < p) :
    BlockPersistence (logPower p) ∧ BlockPersistence (doublePower p) := ⟨logPower_persistence hp, doublePower_persistence hp⟩

theorem slab_alternative {p : ℝ} (hp : 0 < p) :
    (Sustains (logPower p) (logScale p) ∨ Fine.CoarseBreakdown (logPower p)) ∧
    (Sustains (doublePower p) (Higher.doubleLevel p) ∨ Fine.CoarseBreakdown (doublePower p)) := ⟨logPower_alternative hp, doublePower_alternative hp⟩

theorem regular_growth {p : ℝ} (hp : 0 < p) (hle : p ≤ 1) :
    Sustains (doublePower p) (Higher.doubleLevel p) := doublePower_sustains hp hle

theorem mixed_strain {p : ℝ} (hp : 0 < p) :
    MixedEstimate (logPower p) ∧ MixedEstimate (doublePower p) := ⟨logPower_mixed hp,doublePower_mixed hp⟩

theorem local_theory {p : ℝ} (hp : 0 < p) :
    (Local (logPower p) ∧ Continues (logPower p)) ∧
    (Local (doublePower p) ∧ Continues (doublePower p)) := ⟨logPower_theory hp, doublePower_theory hp⟩

theorem double_regular {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    Local (doublePower p) ∧ Regular (doublePower p) := doublePower_regular hp h

theorem log_lifespan {p : ℝ} (hp : 0 < p) :
    TimeScale (logPower p) (fun x => x ^ (-p)) := logPower_time hp

theorem double_lifespan {p : ℝ} (hp : 1 < p) :
    TimeScale (doublePower p) (fun x => (1+log x)^(1-p)) := doublePower_time hp

theorem distortion {p : ℝ} (hp : 0 < p) :
    LipEstimate (logPower p) (logScale p) ∧
    LipEstimate (doublePower p) (Higher.doubleLevel p) := ⟨logPower_estimate hp, doublePower_estimate hp⟩

theorem heat_order {p : ℝ} (hp : 0 < p) :
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Higher.Law n (logPower p) μ} (⌈p⌉₊ - 1) ∧
    IsLeast {n : ℕ | ∃ μ : Measure ℝ, SFinite μ ∧ Higher.Law n (doublePower p) μ} (⌈p⌉₊ - 1) := ⟨Higher.log_law_least hp, Higher.double_law_least hp⟩

theorem compression_bound {f : Field} {u : Point → Point}
    (hv : Velocity single f u) (hf : Rapid f) (hs : agrees f) (n : ℕ) :
    exp (-1) * (exp (-2) / (1024 * π)) *
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * content f j) ≤ -(fderiv ℝ u 0 (1,0)).1 := hv.multiscale hf hs n

theorem moving_box {f : Field} {θ : History} {u : ℝ → Point → Point} {T t r R : ℝ}
    (h : Closed single f T θ u) (ho : OddOdd f) (ha : ∀ z, |f z| ≤ 1)
    (ht : t ∈ Icc 0 T) (hr : 0 < r) (he : r + 4*√π*t ≤ R) :
    (∫ z in Icc (0:ℝ) r ×ˢ Icc (0:ℝ) r, 1 - θ t z) ≤
      (∫ z in Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R, 1 - f z) := h.deficit_box ho ha ht hr he

theorem conservation {m : ℝ → ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point}
    {T t p : ℝ} (hm : ∃ a : ℝ, 0 ≤ a ∧ (m = logPower a ∨ m = doublePower a))
    (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) (hp : 0 < p) :
    Integrable (fun z => |f z| ^ p) ∧ Integrable (fun z => |θ t z| ^ p) ∧
    (∫ z, |θ t z| ^ p) = (∫ z, |f z| ^ p) ∧
    ∀ b : ℝ, 0 ≤ b → volume {z | b < |θ t z|} = volume {z | b < |f z|} := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl,h.1.le⟩
  have hs : SymbolBound m := by
    obtain ⟨a,ha,rfl | rfl⟩ := hm
    · exact SymbolBound.logPower_bound ha
    · exact SymbolBound.doublePower_bound ha
  exact ⟨hf.absolute_moment_integrable hp, (h.rapid_at ht).absolute_moment_integrable hp,
    h.absolute_moment hs ht hp, fun _ hb => h.absolute_superlevel hs ht hb⟩

theorem reciprocal_test {p : ℝ} (hp : 0 ≤ p) :
    (IntegrableOn (fun L => (clock (logPower p) L)⁻¹) (Ioi 4) ↔ 0 < p) ∧
    (IntegrableOn (fun L => (clock (doublePower p) L)⁻¹) (Ioi 4) ↔ 1 < p) := ⟨integrableOn_inv_clock_logPower_iff hp, integrableOn_inv_clock_doublePower_iff hp⟩

theorem strip_limit {L a R : ℕ → ℝ} (hL : Tendsto L atTop atTop) {A C p d g : ℝ}
    (hd : 0 < d) (hg : 0 < g) (ha : ∀ᶠ i in atTop, |a i| ≤ A * Strip.width (L i))
    (hR : ∀ᶠ i in atTop, 0 < R i ∧ log (R i) ≤ C * L i) :
    Tendsto (fun i => L i ^ p * (a i * single (R i / Strip.width (L i)))) atTop (𝓝 0) ∧
    Tendsto (fun i => L i ^ p * (a i * logPower d (R i / Strip.width (L i)))) atTop (𝓝 0) ∧
    Tendsto (fun i => L i ^ p * (a i * doublePower g (R i / Strip.width (L i)))) atTop (𝓝 0) := Strip.xu_limits hL hd hg p ha hR

theorem single_equilibria : Steady.Equilibria := Steady.equilibria

theorem approximate_equilibrium {A f : Field} {S K a b t : ℝ}
    {θ : History} {u : ℝ → Point → Point} (hK : 0 < K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Rapid A) (hs : slope A ≤ K) (hr : ∀ x, |fderiv ℝ A x (Steady.vel A x)| ≤ b)
    (hf : ∀ x, |f x - A x| ≤ a) (h : Closed single f S θ u)
    (ht : t ∈ Icc 0 S) (x : Point) :
    |θ t x - A x| ≤ exp (K * (((4 : ℕ) : ℝ) * √π) * t) * (a + b*t) := Steady.comparison_estimate hK ha hb hA hs hr hf h ht x

theorem single_sustained : Steady.FullSlabs := Steady.full_slabs

theorem single_curve : Precision.ExactSlabs := Precision.exact_slabs

theorem single_depletion : Feed.NoFeed single := Feed.no_feed

theorem single_expense : Feed.Expense single := Feed.expense

theorem single_relative : Feed.Continue single := Feed.continue_single

theorem single_travel : Feed.Travel single := Feed.travel

theorem single_crossing : Feed.Crossing single := Feed.crossing

theorem single_renewal : Feed.Renewal := Feed.renewal

theorem single_ancestry : Feed.Ancestry := Feed.ancestry

theorem single_retention : Transfer.Retention single := Transfer.retention

theorem single_delivery : Transfer.Delivery single := Transfer.delivery

theorem single_filling : Transfer.Filling single := Transfer.filling

end LogEuler.Plane.Verified
