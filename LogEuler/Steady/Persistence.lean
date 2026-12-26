/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Steady.Scale
public import LogEuler.Steady.Marker

/-! A persistent family of actual solutions from stationary reference profiles. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Steady

private theorem quiet_shadow (h : Shadow) {S K ε : ℝ} (hS : 0 < S) (hK : 1 ≤ K) (he : 0 < ε) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
      ∀ {A f : Field}, Flat A K δ → Datum f → slope f ≤ K →
        (∀ x, |f x - A x| ≤ δ) →
          ∃ θ u, Closed single f S θ u ∧ Quiet ε S θ u ∧
            ∀ t ∈ Icc 0 S, slope (θ t) ≤ D ∧ ∀ x, |θ t x - A x| ≤ 1/2 := by
  obtain ⟨δ,D,hδ,hD,h₁⟩ := h S K (1/2) hS hK (by norm_num)
  obtain ⟨a,ha,hsmall⟩ := single_small (D+D) ε (by linarith) he
  let b := min a (min ε (ε/(4*√π)))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨d,_,hd,_,h₂⟩ := h S K (b/2) hS hK (by positivity)
  refine ⟨min δ d,D,lt_min hδ hd,hD,?_⟩
  intro A f hA hf hk hfa
  obtain ⟨θ,u,hθ,hs⟩ := h₁ (A := A)
    ⟨hA.1,hA.2.1,fun x => (hA.2.2 x).trans (min_le_left _ _)⟩
    hf hk (fun x => (hfa x).trans (min_le_left _ _))
  obtain ⟨η,v,hη,ha'⟩ := h₂ (A := A)
    ⟨hA.1,hA.2.1,fun x => (hA.2.2 x).trans (min_le_right _ _)⟩
    hf hk (fun x => (hfa x).trans (min_le_right _ _))
  have hcl (t : ℝ) (ht : t ∈ Icc 0 S) (x) : |θ t x - A x| ≤ b/2 := by
    rw [(unique_single _ _ _ _ _ _ hθ hη _ ht).1]
    exact (ha' t ht).2 x
  refine ⟨θ,u,hθ,?_,hs⟩
  intro s hs' t ht
  have hw (x) : |θ s x - θ t x| ≤ b :=
    (abs_sub_le (θ s x) (A x) (θ t x)).trans (by
      rw [abs_sub_comm (A x)]
      linarith only [hcl s hs' x, hcl t ht x])
  have hb' := le_min_iff.mp (le_refl b)
  have hu := (hθ.2.2.2.2.2 s hs').2.1
  have hv := (hθ.2.2.2.2.2 t ht).2.1
  have hr := hθ.rapid_at hs'
  have hr' := hθ.rapid_at ht
  refine ⟨fun x => (hw x).trans (le_min_iff.mp hb'.2).1,fun x =>
    (hu.single_difference hv hr hr' hb.le hw x).trans ?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*√π)).mp (le_min_iff.mp hb'.2).2
  exact hsmall (hu.sub hv) (hr.sub hr') (fun x => (hw x).trans hb'.1)
    (sub_slope_bound hr hr' (hs s hs').1 (fun z => (hr'.le_slope z).trans (hs t ht).1))

private theorem retained {A g : Field} {n : ℕ}
    (hp : ∀ z : Point, 1 / (2:ℝ)^n ≤ z.1 → z.1 ≤ 1 →
      1 / (2:ℝ)^n ≤ z.2 → z.2 ≤ 1 → A z = 1)
    (hr : Rapid g) (hc : ∀ x, |g x - A x| ≤ 1/2) :
    ∀ j < n, 1/2 ≤ content g j := by
  intro j hj
  have ht : ∀ z ∈ square j, 1/2 * plateauField n z ≤ g z := by
    intro z hz
    have hl : 1 / (2:ℝ)^n ≤ width j := by
      rw [← one_pow n,← div_pow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hu : 2 * width j ≤ 1 := by linarith only [width_le_half j]
    have he := hp z (hl.trans hz.1.1.le) (hz.1.2.le.trans hu) (hl.trans hz.2.1.le)
      (hz.2.2.le.trans hu)
    rw [plateau_square hj hz]
    linarith only [(abs_le.mp (hc z)).1,he]
  have hi := setIntegral_mono_on (((plateau_rapid n).integrable.const_mul (1/2:ℝ)).integrableOn)
    hr.integrable.integrableOn (show MeasurableSet (square j) from box_meas _ _) ht
  rw [integral_const_mul] at hi
  have hh := div_le_div_of_nonneg_right hi (sq_nonneg (width j))
  rwa [mul_div_assoc,← content,plateau_content n j hj,mul_one] at hh

theorem sequence_of_reference (hr : Reference) (hs : Shadow) : Sequence := by
  obtain ⟨C,hC,hA⟩ := hr
  obtain ⟨E,hE,hmarker⟩ := attach
  obtain ⟨Z,_,hLip⟩ := single_estimate
  have hC' : 1 ≤ C + E := by linarith
  refine ⟨C+E,hC',?_⟩
  intro n hn S ε hS he
  let K := (C+E) * Fine.base n
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC' (Fine.base_ge n)
  obtain ⟨δ,D,hδ,hD,hshadow⟩ := quiet_shadow hs hS hK he
  obtain ⟨A,ha,hp⟩ := hA n δ hδ
  let d := gain / 8 * (n:ℝ)^2
  have hd : 0 < d := by
    have := gain_pos
    unfold d
    positivity
  let L := |Z * 1 * logScale 1 (1 + log D)|
  have hL : 0 ≤ L := abs_nonneg _
  obtain ⟨R,hR,hw⟩ := single_modulus D d hD hd
  obtain ⟨f,hf,hclose,hf',b,hb,hb'⟩ :=
    hmarker ha.1 (Fine.outer n) δ (R / exp (L*S)) hδ (by positivity)
  have ha' : slope A ≤ C * Fine.base n := by
    refine ha.2.1.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
    unfold Fine.base Fine.outer
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hk : slope f ≤ K :=
    hf'.trans ((add_le_add ha' le_rfl).trans_eq (add_mul C E (Fine.base n)).symm)
  have hka : slope A ≤ K :=
    ha'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith : 0 ≤ E))
      (zero_le_one.trans (Fine.base_ge n)))
  obtain ⟨θ,u,h,hq,hθ⟩ := hshadow (A := A) ⟨ha.1,hka,ha.2.2⟩ hf hk hclose
  have hgrad (t : ℝ) (ht : t ∈ Icc 0 S) (z : Point) :=
    ((h.rapid_at ht).le_slope z).trans (hθ t ht).1
  have hvel (t : ℝ) (ht : t ∈ Icc 0 S) := (h.2.2.2.2.2 t ht).2.1
  have hlip (t) (ht : t ∈ Icc 0 S) (x y) : ‖u t x - u t y‖ ≤ L * ‖x-y‖ := by
    have hu := (h.bound_iff ht zero_le_one).mpr hf.2.2.2.2.1
    exact (hLip (hvel t ht) (h.rapid_at ht) 1 D zero_lt_one hD hu
      (by rw [one_mul]; exact hgrad t ht) x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hc (t) (ht : t ∈ Icc 0 S) : 2 * d ≤ -(fderiv ℝ (u t) 0 (1,0)).1 := by
    obtain ⟨_,hag,_⟩ := h.symmetry unique_single hf.2.2.1 hf.2.2.2.1 ht
    refine le_trans ?_ (consecutive_square_bound (hvel t ht) (h.rapid_at ht) hag n (1/2)
      (retained hp (h.rapid_at ht) (hθ t ht).2))
    unfold d
    linarith only [mul_nonneg gain_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have he : exp (L * S) * b ≤ R := by
    rw [mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp hb.2
  have hstep := h.trace_persistence_of_symbol SymbolBound.single_bound unique_single hf.2.2.1
    hb.1 (zero_le_one.trans (Fine.base_ge n)) hb' hL hlip he hc
    (fun t ht => hw (hvel t ht) (h.rapid_at ht) (hgrad t ht))
  have hzero := hstep 0 ⟨le_rfl,hS.le⟩
  rw [mul_zero,exp_zero,mul_one,h.2.1] at hzero
  refine ⟨f,θ,u,hf,hzero,hk,h,hq,fun t ht => ⟨?_,hstep t ht⟩⟩
  change d ≤ _
  linarith only [hd,hc t ht]

end LogEuler.Plane.Steady
