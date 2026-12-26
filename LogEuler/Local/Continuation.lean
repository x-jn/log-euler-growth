/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane

/-- A quantitative local existence property. All smoothness, the Fourier law
and the endpoint equation refer to the original planar problem. -/
def Lifespan (m : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ M : ℝ, A ≤ M → ∀ f : Field, Rapid f →
    (∀ x, |f x| ≤ M) → (∀ x, ‖fderiv ℝ f x‖ ≤ M) →
    ∃ θ u, Closed m f (1 / (32 * M ^ 2)) θ u

variable {m : ℝ → ℝ} {f : Field} {T S a t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point}

/-! ### Time translation and gluing -/

/-- The last four clauses of `Closed`, on an arbitrary time set. -/
private def Slab (m : ℝ → ℝ) (I : Set ℝ) (θ : History)
    (u : ℝ → Point → Point) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry θ) (I ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ) ∧
  (∀ a b : ℕ, ∃ C : ℝ, ∀ t ∈ I, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b (θ t) x‖ ≤ C) ∧
  ∀ t ∈ I, ContDiff ℝ ∞ (θ t) ∧ Velocity m (θ t) (u t) ∧
    ∀ x, HasDerivWithinAt (fun s => θ s x) (-(fderiv ℝ (θ t) x (u t x))) I t

private theorem slab_transport (h : Closed m f T θ u) {I : Set ℝ}
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hd : ∀ t, HasDerivAt r 1 t)
    (hmap : MapsTo r I (Icc 0 T)) (he : ∀ s ∈ I, η s = θ (r s) ∧ v s = u (r s)) :
    Slab m I η v := by
  let G : ℝ × Point → ℝ × Point := fun p => (r p.1, p.2)
  have hg : ContDiff ℝ ∞ G := (hr.comp contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo G (I ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun _ h' => ⟨hmap h'.1, mem_univ _⟩
  refine ⟨(h.2.2.1.comp hg.contDiffOn hm).congr ?_,
    (h.2.2.2.1.comp hg.contDiffOn hm).congr ?_, ?_, ?_⟩
  · exact fun p hp => congrFun (he p.1 hp.1).1 p.2
  · exact fun p hp => congrFun (he p.1 hp.1).2 p.2
  · intro i j
    obtain ⟨C, hc⟩ := h.2.2.2.2.1 i j
    refine ⟨C, fun s hs z => ?_⟩
    rw [(he s hs).1]
    exact hc _ (hmap hs) z
  · intro s hs
    obtain ⟨hθ, hu, hp⟩ := h.2.2.2.2.2 (r s) (hmap hs)
    rw [(he s hs).1, (he s hs).2]
    refine ⟨hθ, hu, fun x => ?_⟩
    have hq := (hp x).comp s (hd s).hasDerivWithinAt hmap
    rw [mul_one] at hq
    exact hq.congr (fun w hw => congrFun (he w hw).1 x) (congrFun (he s hs).1 x)

theorem Closed.congr (h : Closed m f T θ u)
    (he : ∀ s ∈ Icc 0 T, η s = θ s ∧ v s = u s) : Closed m f T η v :=
  ⟨h.1, (he 0 ⟨le_rfl, h.1.le⟩).1.trans h.2.1,
    slab_transport h (r := id) contDiff_id hasDerivAt_id (fun _ h' => h') he⟩

theorem Closed.shift (h : Closed m f T θ u) (ha : 0 ≤ a) (hs : 0 < S) (hst : a + S ≤ T) :
    Closed m (θ a) S (fun r => θ (a + r)) (fun r => u (a + r)) := by
  refine ⟨hs, by simp, slab_transport h (r := fun r => a + r)
    (contDiff_const.add contDiff_id) (fun r => (hasDerivAt_id' r).const_add a) ?_
    (fun _ _ => ⟨rfl, rfl⟩)⟩
  exact fun _ hr => ⟨add_nonneg ha hr.1, (add_le_add_right hr.2 a).trans hst⟩

theorem Unique.agree (hu : Unique m) (hθ : Closed m f T θ u) (hη : Closed m f S η v)
    (ht : t ∈ Icc 0 T) (hs : t ∈ Icc 0 S) :
    θ t = η t ∧ u t = v t :=
  hu f (min T S) θ u η v (hθ.restrict (lt_min hθ.1 hη.1) (min_le_left T S))
    (hη.restrict (lt_min hθ.1 hη.1) (min_le_right T S)) t ⟨ht.1, le_min ht.2 hs.2⟩

private theorem slab_join {I J K : Set ℝ} (hl : Slab m I θ u) (hr : Slab m J θ u)
    (hcov : ∀ s ∈ K, (s ∈ I ∧ I ∈ 𝓝[K] s) ∨ (s ∈ J ∧ J ∈ 𝓝[K] s)) :
    Slab m K θ u := by
  have hp {s : ℝ} {x : Point} {L : Set ℝ} (hL : L ∈ 𝓝[K] s) :
      L ×ˢ (univ : Set Point) ∈ 𝓝[K ×ˢ univ] (s, x) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod hL univ_mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s,x⟩ hs
    rcases hcov s hs.1 with h | h
    · exact (hl.1 _ ⟨h.1, hs.2⟩).mono_of_mem_nhdsWithin (hp h.2)
    · exact (hr.1 _ ⟨h.1, hs.2⟩).mono_of_mem_nhdsWithin (hp h.2)
  · rintro ⟨s,x⟩ hs
    rcases hcov s hs.1 with h | h
    · exact (hl.2.1 _ ⟨h.1, hs.2⟩).mono_of_mem_nhdsWithin (hp h.2)
    · exact (hr.2.1 _ ⟨h.1, hs.2⟩).mono_of_mem_nhdsWithin (hp h.2)
  · intro i j
    obtain ⟨A, ha⟩ := hl.2.2.1 i j
    obtain ⟨B, hb⟩ := hr.2.2.1 i j
    refine ⟨max A B, fun s hs x => ?_⟩
    rcases hcov s hs with h | h
    · exact (ha s h.1 x).trans (le_max_left _ _)
    · exact (hb s h.1 x).trans (le_max_right _ _)
  · intro s hs
    rcases hcov s hs with h | h
    · obtain ⟨hθ, hu, hd⟩ := hl.2.2.2 s h.1
      exact ⟨hθ, hu, fun x => (hd x).mono_of_mem_nhdsWithin h.2⟩
    · obtain ⟨hθ, hu, hd⟩ := hr.2.2.2 s h.1
      exact ⟨hθ, hu, fun x => (hd x).mono_of_mem_nhdsWithin h.2⟩

/-- Restart strictly inside a slab. The two solutions agree on an interval of
positive length, so every point of the joined interval has a relative
neighborhood where all the equations and space-time derivatives are inherited. -/
theorem Closed.restart (h : Closed m f T θ u) (hu : Unique m)
    (ha : 0 ≤ a) (hat : a < T) (ht : T ≤ a + S) (hs : Closed m (θ a) S η v) :
    ∃ ψ w, Closed m f (a + S) ψ w ∧ ∀ r ∈ Icc 0 T, ψ r = θ r ∧ w r = u r := by
  let ψ : History := fun r => if r ≤ T then θ r else η (r - a)
  let w : ℝ → Point → Point := fun r => if r ≤ T then u r else v (r - a)
  have hl : ∀ r ∈ Icc 0 T, ψ r = θ r ∧ w r = u r :=
    fun r hr => by simp only [ψ, w, ite_eq_left hr.2, and_self]
  have hshift := h.shift ha (sub_pos.mpr hat) (show a + (T - a) ≤ T by linarith)
  have hr : ∀ r ∈ Icc a (a + S), ψ r = η (r - a) ∧ w r = v (r - a) := by
    intro r h'
    by_cases hle : r ≤ T
    · have he := hu.agree hshift hs (t := r - a)
        ⟨sub_nonneg.mpr h'.1, sub_le_sub_right hle a⟩
        ⟨sub_nonneg.mpr h'.1, by linarith [h'.2]⟩
      simpa only [ψ, w, ite_eq_left hle, show a + (r - a) = r by ring] using he
    · simp only [ψ, w, ite_eq_right hle, and_self]
  have h₁ : Slab m (Icc 0 T) ψ w := (h.congr hl).2.2
  have h₂ : Slab m (Icc a (a + S)) ψ w :=
    slab_transport hs (r := fun r => r - a) (contDiff_id.sub contDiff_const)
      (fun r => (hasDerivAt_id' r).sub_const a)
      (fun _ h' => ⟨sub_nonneg.mpr h'.1, by linarith [h'.2]⟩) hr
  refine ⟨ψ, w, ⟨h.1.trans_le ht, (hl _ ⟨le_rfl, h.1.le⟩).1.trans h.2.1,
    slab_join h₁ h₂ ?_⟩, hl⟩
  intro s h'
  rcases lt_or_ge s T with hlt | hge
  · left
    refine ⟨⟨h'.1, hlt.le⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with r hr hr' using ⟨hr.1, le_of_lt hr'⟩
  · right
    refine ⟨⟨hat.le.trans hge, h'.2⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
      (hat.trans_le hge))] with r hr hr' using ⟨le_of_lt hr', hr.2⟩

/-! ### Quantitative continuation -/

private theorem datum_bounds (hf : Rapid f) :
    ∃ B : ℝ, (∀ x, |f x| ≤ B) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ B := by
  obtain ⟨C, hc⟩ := hf.2 0 0
  obtain ⟨D, hd⟩ := hf.2 0 1
  refine ⟨max C D, fun x => ?_, fun x => ?_⟩
  · apply le_trans _ (le_max_left _ _)
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc x
  · apply le_trans _ (le_max_right _ _)
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hd x

theorem Lifespan.localTheory (hl : Lifespan m) (hu : Unique m) : Local m := by
  obtain ⟨A, -, h⟩ := hl
  refine ⟨hu, fun f hf => ?_⟩
  obtain ⟨B, hb, hg⟩ := datum_bounds hf
  exact ⟨_, h (max A B) (le_max_left _ _) f hf
    (fun x => (hb x).trans (le_max_right _ _)) (fun x => (hg x).trans (le_max_right _ _))⟩

/-- At a single time, a pointwise gradient bound gives a new existence
interval. The scalar bound is needed only for the initial datum. -/
theorem Lifespan.restart (hl : Lifespan m) (hu : Unique m) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    (∀ S ∈ Ioo 0 T, Closed m f S θ u) → ∀ t ∈ Ico 0 T, ∀ M : ℝ, A ≤ M →
    (∀ x, |f x| ≤ M) → (∀ x, ‖fderiv ℝ (θ t) x‖ ≤ M) →
    ∃ ψ w, Closed m f (t + 1 / (32 * M ^ 2)) ψ w ∧
      ∀ r ∈ Icc 0 (t + 1 / (32 * M ^ 2)), r < T → ψ r = θ r ∧ w r = u r := by
  obtain ⟨A, ha, hl⟩ := hl
  refine ⟨A, ha, ?_⟩
  intro f T θ u hs t ht M hm hf hg
  have hp := zero_lt_one.trans_le (ha.trans hm)
  have hd : 0 < 1 / (32 * M ^ 2) := by positivity
  obtain ⟨S, hS, hST⟩ := exists_between (lt_min ht.2 (lt_add_of_pos_right t hd))
  have hn := hs S ⟨ht.1.trans_lt hS, (lt_min_iff.mp hST).1⟩
  have hts : t ∈ Icc 0 S := ⟨ht.1, hS.le⟩
  obtain ⟨η, v, he⟩ := hl M hm _ (hn.rapid_at hts) ((hn.bound_iff hts hp.le).mpr hf) hg
  obtain ⟨ψ, w, hw, -⟩ := hn.restart hu ht.1 hS (lt_min_iff.mp hST).2.le he
  refine ⟨ψ, w, hw, fun r hr hrt => ?_⟩
  obtain ⟨R, hR, hRT⟩ := exists_between hrt
  exact hu.agree hw (hs R ⟨hr.1.trans_lt hR, hRT⟩) hr ⟨hr.1, hR.le⟩

/-- A half-open smooth solution with uniformly bounded spatial gradient
continues strictly beyond the given terminal time. -/
theorem Lifespan.continue_open (hl : Lifespan m) (hu : Unique m) (ht : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    {B : ℝ} (hb : ∀ r ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) :
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r := by
  obtain ⟨A, ha, hr⟩ := hl.restart hu
  obtain ⟨S, hS, hST⟩ := exists_between ht
  have hh := hs S ⟨hS, hST⟩
  have hf : Rapid f := hh.2.1 ▸ hh.rapid_at (t := 0) ⟨le_rfl, hS.le⟩
  obtain ⟨C, hc, -⟩ := datum_bounds hf
  let M := max A (max B C)
  have hA : A ≤ M := le_max_left _ _
  have hB : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hp := zero_lt_one.trans_le (ha.trans hA)
  have hd : 0 < 1 / (32 * M ^ 2) := by positivity
  obtain ⟨r, h₁, h₂⟩ := exists_between (max_lt ht (sub_lt_self T hd))
  have hrt : r ∈ Ico 0 T := ⟨(max_lt_iff.mp h₁).1.le, h₂⟩
  have hgt : T < r + 1 / (32 * M ^ 2) := by linarith [(max_lt_iff.mp h₁).2]
  obtain ⟨ψ, w, hw, he⟩ := hr hs r hrt M hA (fun x => (hc x).trans hC)
    (fun x => (hb r hrt x).trans hB)
  exact ⟨_, hgt, ψ, w, hw, fun s h => he s ⟨h.1, (h.2.trans hgt).le⟩ h.2⟩

/-- A closed solution extends across its terminal endpoint. -/
theorem Lifespan.continue_closed (hl : Lifespan m) (hu : Unique m)
    (h : Closed m f T θ u) :
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Icc 0 T, ψ r = θ r ∧ w r = u r := by
  obtain ⟨B, -, hb⟩ := h.gradient_bound
  obtain ⟨E, hE, ψ, w, hw, -⟩ := hl.continue_open hu h.1
    (fun _ hS => h.restrict hS.1 hS.2.le) (fun r hr => hb r (Ico_subset_Icc_self hr))
  exact ⟨E, hE, ψ, w, hw, fun r hr => hu.agree hw h ⟨hr.1, hr.2.trans hE.le⟩ hr⟩

/-- If no solution reaches `T`, the gradient must exceed *every* admissible
restart size whose guaranteed interval would reach that time. -/
theorem Lifespan.lower_bound (hl : Lifespan m) (hu : Unique m)
    (ht : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hn : ¬ ∃ η v, Closed m f T η v) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ Ico 0 T, ∀ M : ℝ, A ≤ M →
      T - t ≤ 1 / (32 * M ^ 2) → ∃ x, M < ‖fderiv ℝ (θ t) x‖ := by
  obtain ⟨A, ha, hr⟩ := hl.restart hu
  obtain ⟨S, hS, hST⟩ := exists_between ht
  have hh := hs S ⟨hS, hST⟩
  have hf : Rapid f := hh.2.1 ▸ hh.rapid_at (t := 0) ⟨le_rfl, hS.le⟩
  obtain ⟨C, hc, -⟩ := datum_bounds hf
  refine ⟨max A C, ha.trans (le_max_left _ _), fun r hrt M hm hM => ?_⟩
  by_contra! h
  obtain ⟨ψ, w, hw, -⟩ := hr hs r hrt M (max_le_iff.mp hm).1
    (fun x => (hc x).trans (max_le_iff.mp hm).2) h
  exact hn ⟨ψ, w, hw.restrict ht (by linarith)⟩

private theorem eventually_rate_large (ht : 0 < T) {A : ℝ} (hp : 0 < A) :
    ∀ᶠ r in 𝓝[<] T, r ∈ Ico 0 T ∧ A ≤ Real.sqrt (1 / (32 * (T - r))) := by
  have hd : 0 < 1 / (32 * A ^ 2) := by positivity
  filter_upwards [Ioo_mem_nhdsLT (max_lt ht (sub_lt_self T hd))] with r hr
  have hr' := (max_lt_iff.mp hr.1)
  have hrt : r ∈ Ico 0 T := ⟨hr'.1.le, hr.2⟩
  have hd' : 0 < T - r := sub_pos.mpr hr.2
  have hle : A ^ 2 ≤ 1 / (32 * (T - r)) := by
    have hlt : T - r < 1 / (32 * A ^ 2) := by linarith [hr'.2]
    rw [lt_div_iff₀ (by positivity)] at hlt
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hrt, ?_⟩
  simpa only [Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt hle

/-- A terminal lower rate, for every sufficiently late time, at a point
which may depend on the time. No attainment of a supremum is required. -/
theorem Lifespan.lower_rate (hl : Lifespan m) (hu : Unique m)
    (ht : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u)
    (hn : ¬ ∃ η v, Closed m f T η v) :
    ∀ᶠ t in 𝓝[<] T, ∃ x, Real.sqrt (1 / (32 * (T - t))) < ‖fderiv ℝ (θ t) x‖ := by
  obtain ⟨A, ha, h⟩ := hl.lower_bound hu ht hs hn
  have hp := zero_lt_one.trans_le ha
  filter_upwards [eventually_rate_large ht hp] with r hr
  have hd' : 0 < T - r := sub_pos.mpr hr.1.2
  apply h r hr.1 _ hr.2
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  linarith

/-- Even a sequence of times approaching `T` from below at which the
gradient stays below the displayed rate suffices for strict extension. -/
theorem Lifespan.continue_iff (hl : Lifespan m) (hu : Unique m) (ht : 0 < T)
    (hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u) :
    (∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r) ↔
      ∃ᶠ r in 𝓝[<] T, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ Real.sqrt (1 / (32 * (T - r))) := by
  constructor
  · rintro ⟨E, hE, ψ, w, hw, he⟩
    obtain ⟨B, hB, hb⟩ := hw.gradient_bound
    apply Filter.Eventually.frequently
    filter_upwards [eventually_rate_large ht hB] with r hr x
    rw [← (he r hr.1).1]
    exact (hb r ⟨hr.1.1, (hr.1.2.trans hE).le⟩ x).trans hr.2
  · intro hf
    have hex : ∃ η v, Closed m f T η v := by
      by_contra hn
      apply hf
      filter_upwards [hl.lower_rate hu ht hs hn] with r hr
      obtain ⟨x, hx⟩ := hr
      exact fun h => hx.not_ge (h x)
    obtain ⟨η, v, hv⟩ := hex
    obtain ⟨E, hE, ψ, w, hw, -⟩ := hl.continue_closed hu hv
    refine ⟨E, hE, ψ, w, hw, fun r hr => ?_⟩
    obtain ⟨S, hS, hST⟩ := exists_between hr.2
    exact hu.agree hw (hs S ⟨hr.1.trans_lt hS, hST⟩)
      ⟨hr.1, (hr.2.trans hE).le⟩ ⟨hr.1, hS.le⟩

/-! ### Maximal histories and finite-time breakdown -/

/-- Choose the values of any available solution at each time. Uniqueness
makes this one pair of histories solve the equation on every available slab. -/
theorem Unique.compatible_history (hu : Unique m) (f : Field) :
    ∃ θ u, ∀ T : ℝ, (∃ ψ w, Closed m f T ψ w) → Closed m f T θ u := by
  classical
  let W (s : ℝ) (p : Field × (Point → Point)) : Prop :=
    ∃ S ψ w, Closed m f S ψ w ∧ s ∈ Icc 0 S ∧ p.1 = ψ s ∧ p.2 = w s
  let P : ℝ → Field × (Point → Point) :=
    fun s => if h : ∃ p, W s p then Classical.choose h else (0, 0)
  refine ⟨fun s => (P s).1, fun s => (P s).2, ?_⟩
  rintro T ⟨η, v, h⟩
  apply h.congr
  intro r hr
  have hw : ∃ p, W r p := ⟨(η r, v r), T, η, v, h, hr, rfl, rfl⟩
  have hp : W r (P r) := by
    simpa only [P, hw, ↓reduceDIte] using Classical.choose_spec hw
  obtain ⟨S, ψ, w, hs, hsr, he, he'⟩ := hp
  have hg := hu.agree hs h hsr hr
  exact ⟨he.trans hg.1, he'.trans hg.2⟩

/-- For a fixed datum, failure of global solvability determines a finite
maximal open lifespan. The same histories work on all shorter slabs. -/
theorem Lifespan.maximal (hl : Lifespan m) (hu : Unique m) (hf : Rapid f)
    (hn : ¬ ∃ θ u, ∀ S : ℝ, 0 < S → Closed m f S θ u) :
    ∃ T : ℝ, 0 < T ∧ ∃ θ u, (∀ S ∈ Ioo 0 T, Closed m f S θ u) ∧
      (¬ ∃ η v, Closed m f T η v) ∧
      ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ x, M < ‖fderiv ℝ (θ t) x‖ := by
  let D : Set ℝ := {s | ∃ ψ w, Closed m f s ψ w}
  obtain ⟨θ, u, h⟩ := hu.compatible_history f
  obtain ⟨R, ψ, w, hR⟩ := (hl.localTheory hu).2 f hf
  have hr : R ∈ D := ⟨ψ, w, hR⟩
  have hd : D.Nonempty := ⟨R, hr⟩
  have hb : BddAbove D := by
    by_contra h'
    apply hn
    refine ⟨θ, u, fun S hs => ?_⟩
    obtain ⟨S', hs', hss'⟩ := not_bddAbove_iff.mp h' S
    exact (h _ hs').restrict hs hss'.le
  let T := sSup D
  have ht : 0 < T := hR.1.trans_le (le_csSup hb hr)
  have hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u := by
    intro S hS
    obtain ⟨S', hs', hss'⟩ := exists_lt_of_lt_csSup hd hS.2
    exact (h _ hs').restrict hS.1 hss'.le
  have he : ¬ ∃ η v, Closed m f T η v := by
    rintro ⟨η, v, hv⟩
    obtain ⟨E, hE, ζ, z, hz, -⟩ := hl.continue_closed hu hv
    exact hE.not_ge (le_csSup hb (show E ∈ D from ⟨ζ, z, hz⟩))
  refine ⟨T, ht, θ, u, hs, he, fun M => ?_⟩
  by_contra! hM
  obtain ⟨E, hE, ζ, z, hz, -⟩ := hl.continue_open hu ht hs hM
  exact he ⟨ζ, z, hz.restrict ht hE.le⟩

theorem Breakdown.not_regular (h : Breakdown m) : ¬ Regular m := by
  obtain ⟨f, hf, T, ht, _, _, _, he, -⟩ := h
  intro hg
  obtain ⟨η, v, hv⟩ := hg f hf
  exact he ⟨η, v, hv T ht⟩

/-- This equivalence identifies the obstruction to regularity. It does not
decide whether any finite maximal lifespan occurs. -/
theorem not_regular_iff_breakdown (hu : Unique m) (hl : Lifespan m) :
    ¬ Regular m ↔ Breakdown m := by
  refine ⟨fun h => ?_, Breakdown.not_regular⟩
  obtain ⟨f, h'⟩ := not_forall.mp h
  obtain ⟨hf, hn⟩ := not_imp.mp h'
  exact ⟨f, hf, hl.maximal hu hf hn⟩

end LogEuler.Plane
