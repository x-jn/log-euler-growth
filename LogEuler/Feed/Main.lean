/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Threshold
public import LogEuler.Feed.Logarithms

/-! Necessary integrated expense of an unbounded sequence of active gradient scales. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed

variable {f : Field} {θ : History} {T : ℝ} {u : ℝ → Point → Point} {G : ℝ → ℝ}

theorem Relative.tangent {K : ℝ} (h : Relative f K) : Tangent f K :=
  ⟨fun x y s _ => h.1 x y s,fun x y s _ => h.2 x y s⟩

private theorem shifted_lip {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ H : ℝ, 0 < H ∧ ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
      {G : ℝ → ℝ}, Closed single f T θ u → OddOdd f → (∀ z, |f z| ≤ A) →
      Depleted f B 1 → ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
      (∀ s ∈ Icc 0 T, Relative (θ s) (exp (G s))) →
      let I := ∫ s in (0:ℝ)..T, G s
      let b := exp (-(cost*A)*I)
      level 1 (θ T) ≤ (b⁻¹^4 + level 1 f) * exp (H*I) := by
  obtain ⟨H,hH,hV⟩ := threshold hA hB
  refine ⟨H,hH,?_⟩
  intro f T θ u G h ho h₀ hi hc hg hw I b
  have hn : 0 ≤ I := intervalIntegral.integral_nonneg h.1.le
    (fun s hs => zero_le_one.trans (hg s hs))
  have hb : b ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg cost_pos.le (zero_le_one.trans hA))) hn)
  have hb' : 0 < b := exp_pos _
  have hp : 0 ≤ b⁻¹^4 := by positivity
  refine shifted_bound h hp hH hc hg (fun t ht => ?_)
  have ht' := Ioo_subset_Icc_self ht
  have hj : (∫ v in (0:ℝ)..t, G v) ≤ I := by
    have hs : IntervalIntegrable G volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1.le]
      exact hc.mono (Icc_subset_Icc_right ht.2.le)
    have he : IntervalIntegrable G volume t T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.2.le]
      exact hc.mono (Icc_subset_Icc_left ht.1.le)
    unfold I
    rw [← intervalIntegral.integral_add_adjacent_intervals hs he]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2.le
      (fun s hs => zero_le_one.trans (hg s ⟨ht.1.le.trans hs.1,hs.2⟩)))
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  have hd : Depleted (θ t) B b := depleted_at (h.restrict ht.1 ht.2.le) ho hA h₀ hB
    hi (hc.mono hsub) (fun s hs => hg s (hsub hs))
    (fun s hs => (hw s (hsub hs)).tangent) hj
  have hr := h.rapid_at ht'
  have hl := level_ge 1 (θ t)
  exact hV (h.2.2.2.2.2 t ht').2.1 hr (h.parity unique_single ho ht').1 hb' hb
    (le_add_of_nonneg_right (by linarith : 0 ≤ level 1 (θ t))) hd
    (hg t ht') (hw t ht') (hl.trans (le_add_of_nonneg_left hp))
    ((h.bound_iff ht' (zero_le_one.trans hA)).mpr h₀)
    (fun z => (basic_level hr z).trans (exp_le_exp.mpr (by linarith)))

theorem expense : Expense single := by
  intro f hf ho
  obtain ⟨A,hA,h₀⟩ := amplitude hf
  obtain ⟨B,hB,hi⟩ := initial_one hf ho
  obtain ⟨H,hH,hv⟩ := shifted_lip hA hB
  let C := max (1 + level 1 f) (4 * (cost*A) + H)
  have h1 : 1 + level 1 f ≤ C := le_max_left _ _
  have h2 : 4 * (cost*A) + H ≤ C := le_max_right _ _
  have hp := level_pos 1 f
  refine ⟨C,by linarith,?_⟩
  intro T θ u h G hc hg hw
  let I := ∫ r in (0:ℝ)..T, G r
  have hn : 0 ≤ I := intervalIntegral.integral_nonneg h.1.le
    (fun s hs => zero_le_one.trans (hg s hs))
  have ha := zero_lt_one.trans_le hA
  have hcos := cost_pos
  have he : (exp (-(cost*A)*I))⁻¹^4 = exp (4*(cost*A)*I) := by
    rw [neg_mul,exp_neg,inv_inv,← exp_natCast_mul]
    norm_num
    ring_nf
  have hv' := hv h ho h₀ hi hc hg hw
  change level 1 (θ T) ≤ ((exp (-(cost*A)*I))⁻¹^4 + level 1 f) * exp (H*I) at hv'
  rw [he] at hv'
  refine hv'.trans ?_
  calc
    _ ≤ ((1 + level 1 f) * exp (4*(cost*A)*I)) * exp (H*I) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hp.le (one_le_exp_iff.mpr (by positivity)))
    _ = (1+level 1 f) * exp ((4*(cost*A)+H)*I) := by rw [mul_assoc,← exp_add,add_mul (4*(cost*A))]
    _ ≤ C * exp (C*I) := mul_le_mul h1 (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h2 hn)) (exp_pos _).le (by linarith)

theorem continue_single : Continue single := by
  intro f T θ u hT ho hs G hG hw
  obtain ⟨hf,he⟩ := start hT hs
  obtain ⟨C,hC,hE⟩ := expense f hf ho
  obtain ⟨hc,hg,D,hD⟩ := hG
  refine continuation_single hT hs (B := exp (max (level 1 f) (C * exp (C*D)))) ?_
  intro t ht x
  rcases ht.1.eq_or_lt with h|h
  · rw [← h, he]
    exact (basic_level hf x).trans (exp_le_exp.mpr
      ((sub_le_self _ zero_le_one).trans (le_max_left _ _)))
  have hi : t ∈ Ioo 0 T := ⟨h,ht.2⟩
  have hsub : Icc (0:ℝ) t ⊆ Ico 0 T := fun r hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
  have ha := hs t hi
  have hl := hE ha G (hc.mono hsub) (fun s h => hg s (hsub h)) (fun s h => hw s (hsub h))
  have hp := zero_le_one.trans hC
  refine (basic_level (ha.rapid_at ⟨h.le,le_rfl⟩) x).trans (exp_le_exp.mpr ?_)
  exact (sub_le_self _ zero_le_one).trans (hl.trans
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hD t hi) hp)) hp).trans (le_max_right _ _)))

end LogEuler.Plane.Feed

