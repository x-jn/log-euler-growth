/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
import Solution
import Mathlib.Tactic.NormNum

/-! Independent applications of the compared statements. -/
open MeasureTheory Real Set Filter
open LogEuler LogEuler.Plane LogEuler.Plane.Verified

example (f : Field) (hf : Rapid f) :
    ∃ θ u, ∀ T : ℝ, 0 < T →
      Closed (fun r => log (1 + log (1 + r^2))) f T θ u := by
  have e : doublePower 1 = fun r => log (1 + log (1 + r^2)) := by
    funext r
    simp only [doublePower, single, rpow_one]
  rw [← e]
  exact (double_regular zero_le_one le_rfl).2 f hf

example (f : Field) (hf : Rapid f) :
    ∃ θ u, ∀ T : ℝ, 0 < T → Closed (fun _ => 1) f T θ u := by
  have e : doublePower 0 = fun _ => 1 := by
    funext r
    simp only [doublePower,rpow_zero]
  rw [← e]
  exact (double_regular le_rfl zero_le_one).2 f hf

example : Local (logPower (1/99999)) ∧ Continues (logPower (1/99999)) :=
  (local_theory (by norm_num : (0:ℝ) < 1/99999)).1

example : Local (doublePower (7/3)) ∧ Continues (doublePower (7/3)) :=
  (local_theory (by norm_num : (0:ℝ) < 7/3)).2

example : TimeScale single (fun x => x⁻¹) := by
  have e : logPower 1 = single := by
    funext r
    simp only [logPower,rpow_one]
  rw [← e]
  simpa only [rpow_neg_one] using log_lifespan zero_lt_one

example : TimeScale (doublePower 2) (fun x => (1 + log x)⁻¹) := by
  simpa only [show (1:ℝ) - 2 = -1 by norm_num,rpow_neg_one] using
    double_lifespan (by norm_num : (1:ℝ) < 2)

example (B : ℝ) : ∃ f T θ u, UnitDatum f ∧ B < slope f ∧ Closed single f T θ u ∧
    slope (θ T) = slope f ^ (100:ℝ) := by
  obtain ⟨C,_,h⟩ := hitting_time
  obtain ⟨f,T,θ,u,hf,hB,ht,_,_,he,_⟩ := h 100 (by norm_num) B
  exact ⟨f,T,θ,u,hf,(le_max_left _ _).trans_lt hB,ht,he⟩

example (p : ℝ) (hp : 0 < p) (f : Field) (hf : Rapid f) (u : Point → Point)
    (hs : agrees f) (hv : Velocity single f u) :
    (∃ n : ℕ, n = ⌈p⌉₊-1 ∧ ∃ μ : Measure ℝ, SFinite μ ∧ Higher.Law n (logPower p) μ) ∧
    0 ≤ -(fderiv ℝ u 0 (1,0)).1 := by
  exact ⟨⟨_,rfl,(heat_order hp).1.1⟩,by simpa using compression_bound hv hf hs 0⟩

example : Amplifies (logPower (1/65536)) (logScale (1/65536)) :=
  (power_records (by norm_num : (0:ℝ) < 1/65536)).1

example : Amplifies (doublePower (1/2)) (Higher.doubleLevel (1/2)) :=
  (power_records (by norm_num : (0:ℝ) < 1/2)).2

example (B : ℝ) :
    ∃ f T θ u, UnitDatum f ∧ B < slope f ∧ Closed (doublePower (7/3)) f T θ u ∧
      slope (θ T) = slope f ^ (5:ℝ) ∧
      ∀ s ∈ Ico 0 T, slope (θ s) < slope f ^ (5:ℝ) := by
  obtain ⟨_,_,_,_,h⟩ := (power_passage (by norm_num : (0:ℝ) < 7/3)).2
  obtain ⟨f,T,θ,u,hf,hM,H,_,he,hh⟩ := (h 5 (by norm_num)).2 B
  exact ⟨f,T,θ,u,hf,(le_max_left _ _).trans_lt hM,H,he,hh⟩

example : MixedEstimate (logPower (3/2)) :=
  (mixed_strain (by norm_num : (0:ℝ) < 3/2)).1

example (B : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ f θ u, UnitDatum f ∧ B < slope f ∧
      Closed (doublePower 1) f τ θ u ∧
      ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ t ∈ Icc 0 τ,
        slope f / C * exp (c * Higher.doubleLevel 1 (log (slope f)) * t) ≤ slope (θ t) := by
  obtain ⟨c,C,τ,hc,hC,hτ,h⟩ := regular_growth zero_lt_one le_rfl
  obtain ⟨f,θ,u,hf,hB,hsol,hh⟩ := h B
  exact ⟨τ,hτ,f,θ,u,hf,(le_max_left _ _).trans_lt hB,hsol,c,C,hc,hC,hh⟩

example : Sustains (logPower 1) (logScale 1) ∨ Breakdown (logPower 1) :=
  (slab_alternative zero_lt_one).1.imp_right Fine.CoarseBreakdown.breakdown

example : StableSlab (logPower (1/1000)) :=
  (stable_slab (by norm_num : (0:ℝ) < 1/1000)).1

example : BlockPersistence (doublePower (3/2)) :=
  (marker_persistence (by norm_num : (0:ℝ) < 3/2)).2

example :
    ∃ g : Field, OddOdd g ∧ g (1/2,1/2) = 1 ∧
      ∀ x, fderiv ℝ g x (∫ z, g (x-z) • singleKernel z) = 0 := by
  obtain ⟨_,_,hw⟩ := single_equilibria
  obtain ⟨g,hg,_,_,hv,hp⟩ := hw (1/2) (by constructor <;> norm_num)
  exact ⟨g,hg.2.1,hp _ le_rfl le_rfl, fun x => (hv x).2⟩

example {A f : Field} {θ : History} {u : ℝ → Point → Point}
    (hA : Rapid A) (hs : slope A ≤ 1)
    (hr : ∀ x, fderiv ℝ A x (Steady.vel A x) = 0)
    (hf : ∀ x, |f x - A x| ≤ 1) (h : Closed single f 1 θ u) (x : Point) :
    |θ 1 x - A x| ≤ exp (4 * √π) := by
  simpa using approximate_equilibrium zero_lt_one zero_le_one (le_refl 0) hA hs
    (fun y => by rw [hr,abs_zero]) hf h ⟨zero_le_one,le_rfl⟩ x

example (T : ℝ) (ht : 0 < T) : ∃ f θ u, Rapid f ∧ HasCompactSupport f ∧
    exp 1 < slope f ∧ Closed (fun r => log (1 + r^2)) f T θ u ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x, |θ s x - θ t x| ≤ 1/100) ∧
    0 < -(fderiv ℝ (u T) 0 (1,0)).1 := by
  obtain ⟨_,_,hc,_,hw⟩ := single_sustained
  obtain ⟨f,θ,u,hf,hb,_,h,hq,hg⟩ := hw T (exp 1) (1/100) ht le_rfl (by norm_num)
  have hlog := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hb)
  exact ⟨f,θ,u,hf.1,hf.2.1,hb,h,fun s hs t ht' => (hq s hs t ht').1,
    (mul_pos hc (pow_pos hlog 2)).trans_le (hg T ⟨ht.le,le_rfl⟩).1⟩

example :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, ∃ d : ℝ, 0 < d ∧ ∀ S : ℝ, 0 < S →
      ∃ f θ u, HasCompactSupport f ∧ Rapid f ∧ slope f = M ∧
        Closed single f S θ u ∧ ∀ t ∈ Icc 0 S,
          M * exp ((d-d/2)*t) ≤ slope (θ t) ∧ slope (θ t) ≤ M * exp ((d+d/2)*t) := by
  obtain ⟨_,_,M₀,hc,_,h₀,hs⟩ := single_curve
  refine ⟨M₀,fun M hM => ?_⟩
  obtain ⟨d,hd,hw⟩ := hs M hM
  have hl := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (h₀.trans hM))
  have hd' := (mul_pos hc (pow_pos hl 2)).trans_le hd.1
  refine ⟨d,hd',fun S hS => ?_⟩
  obtain ⟨f,θ,u,hf,hm,h,_,hg⟩ := hw S (d/2) hS (half_pos hd')
  exact ⟨f,θ,u,hf.2.1,hf.1,hm,h,fun t ht => (hg t ht).2⟩

#print axioms LogEuler.Plane.Verified.amplification
#print axioms LogEuler.Plane.Verified.hitting_time
#print axioms LogEuler.Plane.Verified.power_records
#print axioms LogEuler.Plane.Verified.power_passage
#print axioms LogEuler.Plane.Verified.uniform_comparison
#print axioms LogEuler.Plane.Verified.stable_slab
#print axioms LogEuler.Plane.Verified.marker_persistence
#print axioms LogEuler.Plane.Verified.slab_alternative
#print axioms LogEuler.Plane.Verified.regular_growth
#print axioms LogEuler.Plane.Verified.mixed_strain
#print axioms LogEuler.Plane.Verified.local_theory
#print axioms LogEuler.Plane.Verified.double_regular
#print axioms LogEuler.Plane.Verified.log_lifespan
#print axioms LogEuler.Plane.Verified.double_lifespan
#print axioms LogEuler.Plane.Verified.distortion
#print axioms LogEuler.Plane.Verified.heat_order
#print axioms LogEuler.Plane.Verified.compression_bound
#print axioms LogEuler.Plane.Verified.moving_box
#print axioms LogEuler.Plane.Verified.conservation
#print axioms LogEuler.Plane.Verified.reciprocal_test
#print axioms LogEuler.Plane.Verified.strip_limit
#print axioms LogEuler.Plane.Verified.single_equilibria
#print axioms LogEuler.Plane.Verified.approximate_equilibrium
#print axioms LogEuler.Plane.Verified.single_sustained
#print axioms LogEuler.Plane.Verified.single_curve

section
variable {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}

example (h : Closed single f T θ u) (ho : OddOdd f) :
    ∃ C G : ℝ, 1 ≤ C ∧ 1 ≤ G ∧ (∀ s ∈ Icc 0 T, Feed.Relative (θ s) (exp G)) ∧
      level 1 (θ T) ≤ C * exp (C * (∫ _s in (0:ℝ)..T, G)) := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at ⟨le_rfl,h.1.le⟩
  obtain ⟨C,hC,hb⟩ := single_expense f hf ho
  obtain ⟨G,hG,hr⟩ := Feed.relative_uniform h
  exact ⟨C,G,hC,hG,hr,hb h (fun _ => G) continuousOn_const (fun _ _ => hG) hr⟩

example (h : Closed single f T θ u) (ho : OddOdd f) {x : Point}
    (hx : 0 < x.1) (hy : 0 < x.2) (hz : θ T x ≠ 0) :
    ∃ X, Characteristic u T X ∧ X T = x ∧ ∀ s ∈ Icc 0 T, θ s (X s) = θ T x := by
  have hf : Rapid f := h.2.1 ▸ h.rapid_at ⟨le_rfl,h.1.le⟩
  obtain ⟨_,_,h₀⟩ := single_travel f hf ho
  obtain ⟨X,hX,he,hc,_⟩ := h₀ h x hx hy hz
  exact ⟨X,hX,he,fun s hs => (hc s hs).2.2⟩

example (hT : 0 < T) (ho : OddOdd f) (hb : ∀ z, |f z| ≤ 1)
    (h : ∀ S ∈ Ioo 0 T, Closed single f S θ u) :
    ∃ a ∈ Ioo 0 T, ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ t ∈ Ioo a T,
      |-(fderiv ℝ (u t) 0 (1,0)).1 -
        (∫ p in mixDomain, mixtureValue (Feed.deep (θ t) B) p)| ≤ C := by
  obtain ⟨_,_,hh⟩ := single_renewal 1 le_rfl
  obtain ⟨a,ha,B,C,hB,hC,hr⟩ := hh hT ho hb h 0 ⟨le_rfl,hT⟩
  exact ⟨a,ha,B,C,hB,hC,fun t ht => (hr t ht).1.2.2.2⟩

end

#print axioms LogEuler.Plane.Verified.single_depletion
#print axioms LogEuler.Plane.Verified.single_expense
#print axioms LogEuler.Plane.Verified.single_relative
#print axioms LogEuler.Plane.Verified.single_travel
#print axioms LogEuler.Plane.Verified.single_crossing
#print axioms LogEuler.Plane.Verified.single_renewal

example {f : Field} {T A : ℝ} {θ : History} {u : ℝ → Point → Point}
    (hT : 0 < T) (hA : 1 ≤ A) (ho : OddOdd f) (hf : ∀ z, |f z| ≤ A)
    (hs : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    (hlarge : ∀ a ∈ Ioo 0 T, ∀ K : ℝ, ∃ t ∈ Ioo a T, K < |-(fderiv ℝ (u t) 0 (1,0)).1|)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico 0 T) (n : ℕ) :
    ∃ s ∈ Ioo t₀ T, ∃ (x : Point) (G B : ℝ) (S : Finset ℝ),
      (n:ℝ) ≤ G ∧ S.card = n ∧ Feed.Separated S ∧
      ∀ h ∈ S, Feed.Stock (θ s) A G B x h := by
  obtain ⟨c,hc,ha⟩ := single_ancestry A hA
  obtain ⟨a,hat,hg,B,h⟩ := ha hT ho hf hs t₀ ht₀ n
  obtain ⟨C,_,hr⟩ := (h 1).2.2.1
  obtain ⟨t,ht,hl⟩ := hlarge a ⟨ht₀.1.trans_lt hat.1,hat.2⟩ C
  obtain ⟨x,hx⟩ := (hr t ht).2.1 hl
  obtain ⟨X,_,_,_,hp⟩ := (h 0).2.2.2 t ht x hx
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (mul_lt_mul_of_pos_left hx.2.2.2 hc)
  obtain ⟨s,hst,_,_,hs'⟩ := hp r hr₁ hr₂
  have hsu := hst.2.trans ht.2
  have hg' := (le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one).trans (hg s ⟨hst.1,hsu⟩)
  obtain ⟨S,hS,hsep,hsup⟩ := hs' n hg'
  exact ⟨s,⟨hat.1.trans hst.1,hsu⟩,X s,_,B 0,S,hg',hS,hsep,
    fun h hh => (hsup h hh).2.1⟩

#print axioms LogEuler.Plane.Verified.single_ancestry

example {f : Field} {θ : History} {u : Saddle.Wind} {T : ℝ}
    (h : Closed single f T θ u) (ho : OddOdd f)
    {n : ℕ} {F : Fin n → ℝ × Point → ℝ} (he : Transfer.Outflow F u 0 T)
    (hb : volume (Transfer.regionAt F 0 ∩ f ⁻¹' Iio 1) = 0) :
    volume (Transfer.interiorAt F T ∩ θ T ⁻¹' Iio 1) = 0 := by
  have hw := single_retention h ho le_rfl h.1.le le_rfl F he (Iio (1:ℝ)) measurableSet_Iio
  rw [h.2.1,hb] at hw
  exact le_bot_iff.mp hw

example {f : Field} {θ : History} {u : Saddle.Wind} {T : ℝ}
    (h : Closed single f T θ u) (ho : OddOdd f)
    {n : ℕ} {F : Fin n → ℝ × Point → ℝ} (he : Transfer.Outflow F u 0 T)
    (hb : volume (Transfer.regionAt F 0 ∩ f ⁻¹' Iio 1) = 0)
    (k r : ℕ) (hr : 0 < r)
    (hs : ∀ j < r, square (k+j) ⊆ Transfer.interiorAt F T) :
    ∀ j < r, 1/2 ≤ content (Transfer.selection (θ T) 1 k r) (k+j) := by
  exact (single_delivery h ho le_rfl h.1.le le_rfl zero_lt_one F he k r hr hs
    (by rw [h.2.1,hb]; exact bot_le)).2.1

example (r : ℕ) (hr : 0 < r) :
    ∃ (k : ℕ) (f : Field) (T : ℝ) (θ : History) (u : Saddle.Wind),
      Closed single f T θ u ∧ (∀ x y : ℝ, |x| ≤ (1/2:ℝ)^k → f (x,y) = 0) ∧
      ∀ t ∈ Icc (T/2) T, gain * (r:ℝ)^2 ≤ -(fderiv ℝ (u t) 0 (1,0)).1 ∧
        ∀ j < r, ∀ z ∈ square (k+j), θ t z = 1 := by
  obtain ⟨K,D,_,_,_,_,_,_,hf⟩ := single_filling
  obtain ⟨f,θ,u,T,_,he,_,_,h,hb⟩ := hf r hr
  refine ⟨K*r,f,T,θ,u,h,he.2.2.2.2.2.2.1,?_⟩
  intro t ht
  obtain ⟨ha,_,_,hp,hq⟩ := hb t ht
  exact ⟨hp.trans hq,fun j hj => (ha j hj).1⟩

#print axioms LogEuler.Plane.Verified.single_retention
#print axioms LogEuler.Plane.Verified.single_delivery
#print axioms LogEuler.Plane.Verified.single_filling

open scoped Topology
example (B : ℝ) : ∃ f, UnitDatum f ∧ B < slope f := by
  obtain ⟨_,_,_,_,_,_,h⟩ := amplification
  obtain ⟨f,hf,hB,_⟩ := h B
  exact ⟨f,hf,hB⟩

example : UniformComparison (logPower (1/32)) :=
  (uniform_comparison (p := 1/32) (by norm_num)).1

example : LipEstimate (doublePower 1) (Higher.doubleLevel 1) :=
  (distortion zero_lt_one).2

example : ¬ IntegrableOn (fun L => (clock (doublePower 1) L)⁻¹) (Ioi 4) :=
  fun h => (lt_irrefl (1:ℝ)) ((reciprocal_test zero_le_one).2.mp h)

example {f : Field} {θ : History} {u : ℝ → Point → Point} {T r R : ℝ}
    (h : Closed single f T θ u) (ho : OddOdd f) (ha : ∀ z, |f z| ≤ 1)
    (hr : 0 < r) (he : r + 4*√π*T ≤ R) :
    (∫ z in Icc (0:ℝ) r ×ˢ Icc (0:ℝ) r, 1 - θ T z) ≤
      (∫ z in Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R, 1 - f z) :=
  moving_box h ho ha ⟨h.1.le, le_rfl⟩ hr he

example {f : Field} {θ : History} {u : ℝ → Point → Point} {T : ℝ}
    (h : Closed (doublePower 1) f T θ u) :
    volume {z | (1:ℝ)/2 < |θ T z|} = volume {z | (1:ℝ)/2 < |f z|} :=
  (conservation ⟨1,zero_le_one,Or.inr rfl⟩ h ⟨h.1.le,le_rfl⟩
    (p := 2) (by norm_num)).2.2.2 _ (by norm_num)

example {L a R : ℕ → ℝ} (hL : Tendsto L atTop atTop) {A C p : ℝ}
    (ha : ∀ᶠ i in atTop, |a i| ≤ A * Strip.width (L i))
    (hR : ∀ᶠ i in atTop, 0 < R i ∧ log (R i) ≤ C * L i) :
    Tendsto (fun i => L i ^ p * (a i * single (R i / Strip.width (L i)))) atTop (𝓝 0) :=
  (strip_limit hL (p := p) zero_lt_one zero_lt_one ha hR).1

open LogEuler.Plane.Feed

example {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
    (ht : 0 < T) (ho : OddOdd f) (h : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    (G : ℝ → ℝ) (hG : Budget T G)
    (hc : ∀ t ∈ Ico 0 T, Tangent (θ t) (exp (G t))) :
    ∃ B b : ℝ, 1 ≤ B ∧ 0 < b ∧ Depleted (θ 0) B b := by
  obtain ⟨B,b,hB,hb,hd⟩ := single_depletion ht ho h G hG hc
  exact ⟨B,b,hB,hb,hd 0 ⟨le_rfl,ht⟩⟩

example {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
    (ht : 0 < T) (ho : OddOdd f) (h : ∀ S ∈ Ioo 0 T, Closed single f S θ u)
    (G : ℝ → ℝ) (hG : Budget T G)
    (hc : ∀ t ∈ Ico 0 T, Relative (θ t) (exp (G t))) :
    ∃ E > T, ∃ ψ w, Closed single f E ψ w := by
  obtain ⟨E,hE,ψ,w,he,_⟩ := single_relative ht ho h G hG hc
  exact ⟨E,hE,ψ,w,he⟩

example : ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {t : ℝ} {θ : History} {u : ℝ → Point → Point},
    Closed single f t θ u → OddOdd f → (∀ z, |f z| ≤ 1) →
    ∀ {X : ℝ → Point}, Characteristic u t X →
    (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2) →
    ∀ {a T : ℝ}, 0 ≤ a → a < t → t ≤ T → T-a ≤ c →
    Feed.budgetValue 0 c T a (depth (X a)) < Feed.budgetValue 0 c T t (depth (X t)) →
    ∃ s ∈ Ioo a t, ¬Probe (θ s) (X s) (exp (c / (T-s))) :=
  single_crossing 1 le_rfl 0
