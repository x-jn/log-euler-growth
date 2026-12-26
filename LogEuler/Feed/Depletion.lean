/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Flow

/-! Uniform depletion from the time integral of relative tangential increments. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {f : Field} {T t : ℝ} {u : ℝ → Point → Point} {θ : History}

theorem amplitude (hf : Rapid f) : ∃ A : ℝ, 1 ≤ A ∧ ∀ z, |f z| ≤ A := by
  obtain ⟨C,hC⟩ := hf.2 0 0
  refine ⟨max 1 C,le_max_left _ _,fun z => ?_⟩
  exact le_max_of_le_right (by simpa using hC z)

theorem start (hT : 0 < T) (hs : ∀ S ∈ Ioo 0 T, Closed single f S θ u) :
    Rapid f ∧ θ 0 = f := by
  obtain ⟨c,hc,hc'⟩ := exists_between hT
  have h := hs c ⟨hc,hc'⟩
  exact ⟨h.2.1 ▸ h.rapid_at ⟨le_rfl,hc.le⟩,h.2.1⟩

private theorem terminal_pos {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 T))
    (ht : 0 < g T) (hn : ∀ r ∈ Icc 0 T, g r ≠ 0) (hs : t ∈ Icc 0 T) : 0 < g t := by
  by_contra! h
  obtain ⟨s,hs',hz⟩ := intermediate_value_Icc hs.2 (hc.mono (Icc_subset_Icc_left hs.1))
    (show (0:ℝ) ∈ Icc (g t) (g T) from ⟨h,ht.le⟩)
  exact hn s ⟨hs.1.trans hs'.1,hs'.2⟩ hz

theorem carrier (h : Closed single f T θ u) (ho : OddOdd f) {x : Point}
    (hx : 0 < x.1) (hy : 0 < x.2) (hz : θ T x ≠ 0) :
    ∃ X : ℝ → Point, Characteristic u T X ∧ X T = x ∧
      ∀ s ∈ Icc 0 T, 0 < (X s).1 ∧ 0 < (X s).2 := by
  have ht : T ∈ Icc (0:ℝ) T := ⟨h.1.le, le_rfl⟩
  obtain ⟨X,hX,he⟩ := h.characteristic_nonzero ht hz
  subst x
  have hn (s : ℝ) (hs : s ∈ Icc 0 T) : (X s).1 * (X s).2 ≠ 0 := by
    intro h0
    apply hz
    rw [h.conserved hX ht, ← h.conserved hX hs]
    exact (h.parity unique_single ho hs).1.vanish h0
  have hp (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < (X s).1 ∧ 0 < (X s).2 :=
    ⟨terminal_pos hX.1.fst hx (fun r hr => left_ne_zero_of_mul (hn r hr)) hs,
      terminal_pos hX.1.snd hy (fun r hr => right_ne_zero_of_mul (hn r hr)) hs⟩
  exact ⟨X,hX,rfl,hp⟩

theorem depleted_at {A B D : ℝ} {G : ℝ → ℝ}
    (h : Closed single f T θ u) (ho : OddOdd f) (hA : 1 ≤ A) (h₀ : ∀ z, |f z| ≤ A)
    (hB : 1 ≤ B) (hi : Depleted f B 1) (hG : ContinuousOn G (Icc 0 T))
    (hg : ∀ r ∈ Icc 0 T, 1 ≤ G r) (hw : ∀ r ∈ Icc 0 T, Tangent (θ r) (exp (G r)))
    (hD : (∫ s in (0:ℝ)..T, G s) ≤ D) :
    Depleted (θ T) B (exp (-(cost * A) * D)) := by
  intro x hx hy
  have hB' := zero_lt_one.trans_le hB
  by_cases hz : θ T x = 0
  · rw [hz,abs_zero]
    positivity
  have ht : T ∈ Icc (0:ℝ) T := ⟨h.1.le, le_rfl⟩
  obtain ⟨X,hX,he,hp⟩ := carrier h ho hx hy hz
  subst x
  obtain ⟨hx',hy'⟩ := hp 0 ⟨le_rfl,h.1.le⟩
  have hh := depth_growth h ho hA h₀ hG hg
    (fun s hs => (hw s hs).probe (one_le_exp_iff.mpr (zero_le_one.trans (hg s hs)))
      (hp s hs).1 (hp s hs).2) hX hp
  have hq := mul_le_mul_of_nonpos_left hD
    (neg_nonpos.mpr (mul_nonneg cost_pos.le (zero_le_one.trans hA)))
  have hq' := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hq)
    (zero_le_one.trans (depth_bounds hx hy).1)).trans hh
  rw [h.conserved hX ht]
  exact (hi _ hx' hy').trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hq'])) hB'.le)

theorem no_feed : NoFeed single := by
  intro f T θ u hT ho hs G hG hw
  obtain ⟨hf,he⟩ := start hT hs
  obtain ⟨A,hA,h₀⟩ := amplitude hf
  obtain ⟨B,hB,hi⟩ := initial_one hf ho
  obtain ⟨hc,hg,D,hD⟩ := hG
  refine ⟨B,exp (-(cost*A) * D),hB,exp_pos _,fun t ht => ?_⟩
  obtain ⟨S,hS,hS'⟩ := exists_between ht.2
  have hp := ht.1.trans_lt hS
  have h := hs S ⟨hp,hS'⟩
  obtain ⟨hc',hg',hD'⟩ := budget_on hg hD ⟨hp,hS'⟩ hc
  have hw' (r : ℝ) (hr : r ∈ Icc 0 S) := hw r ⟨hr.1,hr.2.trans_lt hS'⟩
  rcases ht.1.eq_or_lt with he'|ht'
  · have hD0 := hD' 0 ⟨le_rfl,hp.le⟩
    rw [intervalIntegral.integral_same] at hD0
    rw [← he',he]
    have hh : exp (-(cost*A)*D) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg cost_pos.le (zero_le_one.trans hA))) hD0)
    intro x hx hy
    exact (hi _ hx hy).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hh)
        (zero_le_one.trans (depth_bounds hx hy).1))) (zero_le_one.trans hB))
  · have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right hS.le
    exact depleted_at (h.restrict ht' hS.le) ho hA h₀ hB hi (hc'.mono hsub)
      (fun r hr => hg' r (hsub hr)) (fun r hr => hw' r (hsub hr)) (hD' _ ⟨ht.1,hS.le⟩)

end LogEuler.Plane.Feed

