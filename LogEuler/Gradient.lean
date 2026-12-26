/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.SingleVelocity
public import LogEuler.Transport
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Quantitative control of compression and gradient growth for classical solutions. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
  {X Y : ℝ → Point} {A D : ℝ → ℝ}

/-- A continuous function with a differentiable lower support of nonnegative
slope at every interior point cannot decrease between the endpoints. -/
private theorem support_comparison {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ φ : ℝ → ℝ, ∃ d : ℝ, HasDerivAt φ d s ∧
      0 ≤ d ∧ φ s = g s ∧ ∀ z, φ z ≤ g z) :
    g a ≤ g b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  by_contra! hlt
  let ε := (g a - g b) / (2 * (b-a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (mul_pos zero_lt_two (sub_pos.mpr hab))
  let G := fun z => g z + ε * z
  have hG : ContinuousOn G (Icc a b) := hg.add (by fun_prop)
  have hgap : G b < G a := by
    have he : ε * (2 * (b-a)) = g a - g b :=
      div_mul_cancel₀ _ (mul_pos zero_lt_two (sub_pos.mpr hab)).ne'
    dsimp only [G]
    linarith
  -- Start strictly inside the interval so that no endpoint derivative is needed.
  have : NeBot (𝓝[Ioo a b] a) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hab.ne]
    exact left_mem_Icc.mpr hab.le)
  have hga : Tendsto G (𝓝[Ioo a b] a) (𝓝 (G a)) :=
    (hG a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self
  obtain ⟨c, hc, hc'⟩ := (eventually_mem_nhdsWithin.and (hga.eventually (Ioi_mem_nhds hgap))).exists
  have hcb : c ≤ b := hc.2.le
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hcb)
    (hG.mono (Icc_subset_Icc_left hc.1.le))
  have hsb : s < b := lt_of_le_of_ne hs.2 (by
    intro he
    subst s
    exact (show G b < G c from hc').not_ge (hm (left_mem_Icc.mpr hcb)))
  obtain ⟨φ,d,hφ,hd',he,hb⟩ := hd s ⟨hc.1.trans_le hs.1, hsb⟩
  have hv := hφ.add ((hasDerivAt_id' s).const_mul ε)
  apply (show 0 < d + ε * 1 from add_pos_of_nonneg_of_pos hd' (by simpa)).not_ge
  apply le_of_tendsto hv.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hsb)] with q hq
  have hsq : s + q ∈ Icc c b :=
    ⟨hs.1.trans (le_add_of_nonneg_right hq.1.le), by linarith [hq.2]⟩
  rw [smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hq.1.le)
  apply sub_nonpos.mpr
  change φ (s+q) + ε * (s+q) ≤ φ s + ε*s
  rw [he]
  exact (add_le_add_left (hb _) _).trans (hm hsq)

/-- Quantitative non-compression along just two trajectories. It suffices to
control the velocity difference projected onto a supporting functional of
the displacement in the coordinate maximum norm. The choice of functional
need not have any time regularity. -/
theorem Characteristic.separation_of_projected_bound
    (hX : Characteristic u T X) (hY : Characteristic u T Y)
    (hA : ContinuousOn A (Icc 0 T)) (h0 : A 0 = 0)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt A (D s) s)
    (hu : ∀ s ∈ Ioo 0 T, ∃ l : Point →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧
      l (Y s - X s) = ‖Y s - X s‖ ∧
      -(D s * ‖Y s - X s‖) ≤ l (u s (Y s) - u s (X s)))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖Y 0 - X 0‖ ≤ Real.exp (A t) * ‖Y t - X t‖ := by
  let g := fun s => Real.exp (A s) * ‖Y s - X s‖
  have hg : ContinuousOn g (Icc 0 T) := (Real.continuous_exp.comp_continuousOn hA).mul (hY.1.sub hX.1).norm
  suffices g 0 ≤ g t by simpa only [g, h0, Real.exp_zero, one_mul] using this
  apply support_comparison ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
  intro s hs
  have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
  obtain ⟨l, hl, hl', hb⟩ := hu s hs'
  have hv : HasDerivAt (fun r => l (Y r - X r)) (l (u s (Y s) - u s (X s))) s :=
    l.hasFDerivAt.comp_hasDerivAt (l := l) (l' := l) s ((hY.2 s hs').sub (hX.2 s hs'))
  refine ⟨_, _, (hd s hs').exp.mul hv, ?_, ?_, ?_⟩
  · rw [hl', mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le (neg_le_iff_add_nonneg'.mp hb)
  · simp only [Pi.mul_apply, g, hl']
  · intro z
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (le_abs_self _).trans (by simpa using l.le_of_opNorm_le hl (Y z - X z))

private theorem projected_of_norm {x v : Point} {d : ℝ} (hv : ‖v‖ ≤ d * ‖x‖) :
    ∃ l : Point →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧ l x = ‖x‖ ∧ -(d * ‖x‖) ≤ l v := by
  obtain ⟨l, hl, hx⟩ := exists_dual_vector'' ℝ x
  refine ⟨l, hl, by simpa using hx, ?_⟩
  have h : |l v| ≤ ‖v‖ := by simpa using l.le_of_opNorm_le hl v
  exact (neg_le_neg (h.trans hv)).trans (neg_abs_le _)

/-- A bound on the accumulated compression along all pairs with nonzero scalar
levels controls the full spatial derivative, including on the zero set. -/
theorem Closed.gradient_growth_of_separation (h : Closed m f T θ u)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hsep : ∀ X Y, Characteristic u T X → Characteristic u T Y →
      f (X 0) ≠ 0 → f (Y 0) ≠ 0 → f (X 0) ≠ f (Y 0) →
      ‖Y 0 - X 0‖ ≤ B * ‖Y t - X t‖)
    (x : Point) : ‖fderiv ℝ (θ t) x‖ ≤ M * B := by
  by_contra! hx
  obtain ⟨X,Y,hX,hY,_,_,hX0,hY0,hgt⟩ :=
    (h.gradient_iff_compression ht (mul_nonneg hM hB) isOpen_univ convex_univ).mp
      ⟨x, mem_univ _, hx⟩
  have hne : f (X 0) ≠ f (Y 0) := by
    intro he
    rw [he, sub_self, abs_zero] at hgt
    exact hgt.not_ge (mul_nonneg (mul_nonneg hM hB) (norm_nonneg _))
  obtain ⟨z, _, hz⟩ := h.segment_gradient hX hY ⟨le_rfl, h.1.le⟩
  rw [h.2.1] at hz
  apply hgt.not_ge
  rw [mul_assoc]
  exact hz.trans (mul_le_mul (hf z) (hsep X Y hX hY hX0 hY0 hne) (norm_nonneg _) hM)

/-- It suffices to bound integrated compression on each pair carrying two
different nonzero scalar levels. Both the majorant and its primitive may
depend on the pair. -/
theorem Closed.gradient_growth_of_projected_bound (h : Closed m f T θ u)
    {M B : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T)
    (hu : ∀ X Y, Characteristic u T X → Characteristic u T Y →
      f (X 0) ≠ 0 → f (Y 0) ≠ 0 → f (X 0) ≠ f (Y 0) →
      ∃ A D : ℝ → ℝ, ContinuousOn A (Icc 0 T) ∧ A 0 = 0 ∧ A t ≤ B ∧
        (∀ s ∈ Ioo 0 T, HasDerivAt A (D s) s) ∧
        ∀ s ∈ Ioo 0 T, ∃ l : Point →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧
          l (Y s - X s) = ‖Y s - X s‖ ∧
          -(D s * ‖Y s - X s‖) ≤ l (u s (Y s) - u s (X s)))
    (x : Point) : ‖fderiv ℝ (θ t) x‖ ≤ M * Real.exp B := by
  apply h.gradient_growth_of_separation hM (Real.exp_pos B).le hf t ht _ x
  intro X Y hX hY hX0 hY0 hne
  obtain ⟨A, D, hA, h0, hB, hd, hp⟩ := hu X Y hX hY hX0 hY0 hne
  exact (hX.separation_of_projected_bound hY hA h0 hd hp t ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) (norm_nonneg _))

private theorem primitive_on_interval (hD : ContinuousOn D (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0:ℝ)..t, D s) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => ∫ s in (0:ℝ)..r, D s) (D t) t := by
  constructor
  · apply (intervalIntegral.continuousOn_primitive (μ := volume) (hD.integrableOn_Icc)).congr
    exact fun _ ht => intervalIntegral.integral_of_le ht.1
  · intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1.le]
      exact hD.mono (Icc_subset_Icc_right ht.2.le)
    · exact (hD.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hD.continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- The classical Grönwall bound with a continuous time-dependent spatial
Lipschitz estimate. Only interior times enter the velocity hypothesis. -/
theorem Closed.gradient_growth_integral (h : Closed m f T θ u) {M : ℝ}
    (hM : 0 ≤ M) (hD : ContinuousOn D (Icc 0 T))
    (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hu : ∀ t ∈ Ioo 0 T, ∀ x y, ‖u t x - u t y‖ ≤ D t * ‖x-y‖)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) :
    ‖fderiv ℝ (θ t) x‖ ≤ M * Real.exp (∫ s in (0:ℝ)..t, D s) := by
  obtain ⟨hA, hd⟩ := primitive_on_interval hD
  apply h.gradient_growth_of_projected_bound hM hf t ht _ x
  intro X Y _ _ _ _ _
  exact ⟨_, D, hA, by simp, le_rfl, hd,
    fun s hs => projected_of_norm (hu s hs (Y s) (X s))⟩

/-- Exponential control of the classical gradient with a uniform spatial
Lipschitz bound on the velocity. -/
theorem Closed.gradient_growth (h : Closed m f T θ u) {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) :
    ‖fderiv ℝ (θ t) x‖ ≤ M * Real.exp (L*t) := by
  let K : ℝ≥0 := ⟨L, hL⟩
  simpa only [show (K : ℝ) = L from rfl, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t L] using
    h.gradient_growth_integral (D := fun _ => (K : ℝ)) hM continuousOn_const hf
      (fun s hs => hu s (Ioo_subset_Icc_self hs)) t ht x

/-! ### Trajectories through arbitrary points

Spatially Lipschitz velocities can grow linearly at infinity. Truncate only
the spatial input and bound the truncated solution in both time directions
by the same Grönwall majorant, independent of the truncation radius. -/

private theorem forward_control {a b t s L C : ℝ} {V : ℝ → Point}
    (hd : ∀ r ∈ Icc a b, HasDerivWithinAt X (V r) (Icc a b) r)
    (hv : ∀ r ∈ Icc a b, ‖V r‖ ≤ L * ‖X r‖ + C)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc t b) :
    ‖X s‖ ≤ gronwallBound ‖X t‖ L C (s-t) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le (f' := V)
    ((HasDerivWithinAt.continuousOn hd).mono (Icc_subset_Icc_left ht.1)) _ le_rfl _ s hs
  · intro r hr
    have har := ht.1.trans hr.1
    exact (hd r ⟨har, hr.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left har))
  · exact fun r hr => hv r ⟨ht.1.trans hr.1, hr.2.le⟩

private theorem two_sided_control {t s L C : ℝ} {V : ℝ → Point}
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (V r) (Icc 0 T) r)
    (hv : ∀ r ∈ Icc 0 T, ‖V r‖ ≤ L * ‖X r‖ + C)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖X s‖ ≤ gronwallBound ‖X t‖ L C |s-t| := by
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact forward_control hd hv ht ⟨hts, hs.2⟩
  have hr {r : ℝ} (h : r ∈ Icc (-T) 0) : -r ∈ Icc 0 T :=
    ⟨neg_nonneg.mpr h.2, neg_le.mp h.1⟩
  have hd' (r : ℝ) (h : r ∈ Icc (-T) 0) :
      HasDerivWithinAt (fun z => X (-z)) (-(V (-r))) (Icc (-T) 0) r := by
    have hw := (hd _ (hr h)).scomp r
      (((hasDerivAt_id' r).neg).hasDerivWithinAt (s := Icc (-T) 0)) (fun _ h' => hr h')
    simpa only [Function.comp_def, neg_smul, one_smul] using hw
  have hv' (r : ℝ) (h : r ∈ Icc (-T) 0) : ‖-(V (-r))‖ ≤ L * ‖X (-r)‖ + C := by
    rw [norm_neg]
    exact hv _ (hr h)
  have h' := forward_control hd' hv' (t := -t) (s := -s)
    ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩ ⟨neg_le_neg hst, neg_nonpos.mpr hs.1⟩
  rw [neg_neg, neg_neg] at h'
  rw [abs_of_nonpos (sub_nonpos.mpr hst), show -(s-t) = -s - -t by ring]
  exact h'

private theorem box_projection {R : ℝ} (hR : 0 ≤ R) :
    ∃ P : Point → Point, (∀ x, ‖P x‖ ≤ R) ∧ (∀ x, ‖x‖ ≤ R → P x = x) ∧
      ∀ x y, ‖P x - P y‖ ≤ ‖x-y‖ := by
  let q := projIcc (-R) R (neg_le_self hR)
  refine ⟨fun x => (q x.1, q x.2), ?_, ?_, ?_⟩
  · intro x
    exact max_le (abs_le.mpr (q x.1).property) (abs_le.mpr (q x.2).property)
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp (show max ‖x.1‖ ‖x.2‖ ≤ R from hx)
    simp only [q, projIcc_of_mem _ (abs_le.mp hx₁), projIcc_of_mem _ (abs_le.mp hx₂)]
  · intro x y
    have hq (a b : ℝ) : dist (q a) (q b) ≤ dist a b := by
      simpa only [NNReal.coe_one, one_mul] using
        (LipschitzWith.projIcc (neg_le_self hR)).dist_le_mul a b
    rw [← dist_eq_norm, ← dist_eq_norm, Prod.dist_eq, Prod.dist_eq (x := x)]
    exact max_le_max (hq _ _) (hq _ _)

/-- A two-sided characteristic through an arbitrary point of the slab.
The endpoint derivatives are taken relative to the time interval. -/
theorem Closed.path_deriv (h : Closed m f T θ u) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Point) :
    ∃ X : ℝ → Point, X t = x ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt X (u s (X s)) (Icc 0 T) s := by
  have hc (y : Point) : ContinuousOn (fun s => u s y) (Icc 0 T) :=
    h.2.2.2.1.continuousOn.comp' (f := fun s => (s,y)) (by fun_prop)
      (fun _ hs => ⟨hs, mem_univ _⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  let R := gronwallBound ‖x‖ L C T
  have hR : 0 ≤ R := by
    have hg := gronwallBound_mono (norm_nonneg x) hC0 hL h.1.le
    rw [gronwallBound_x0] at hg
    exact (norm_nonneg _).trans hg
  obtain ⟨P, hpR, hpid, hp⟩ := box_projection hR
  have hp' (y : Point) : ‖P y‖ ≤ ‖y‖ := by
    simpa only [hpid 0 (by simpa using hR), sub_zero] using hp y 0
  let W := fun s y => u s (P y)
  have hw (s : ℝ) (hs : s ∈ Icc 0 T) (y : Point) : ‖W s y‖ ≤ L * ‖P y‖ + C := by
    refine (norm_le_norm_sub_add (u s (P y)) (u s 0)).trans
      (add_le_add ?_ (hC s hs))
    simpa only [sub_zero] using hu s hs (P y) 0
  let B : ℝ≥0 := ⟨L * R + C, by positivity⟩
  let a : ℝ≥0 := ⟨(B : ℝ) * T, mul_nonneg B.val_nonneg h.1.le⟩
  have hPic : IsPicardLindelof W (⟨t, ht⟩ : Icc (0:ℝ) T) x a 0 B ⟨L, hL⟩ := by
    constructor
    · intro s hs
      apply LipschitzOnWith.of_dist_le_mul
      intro y _ z _
      rw [dist_eq_norm, dist_eq_norm]
      exact (hu s hs (P y) (P z)).trans (mul_le_mul_of_nonneg_left (hp y z) hL)
    · exact fun y _ => hc (P y)
    · exact fun s hs y _ => (hw s hs y).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hpR y) hL) le_rfl)
    · change (B : ℝ) * max (T - t) (t - 0) ≤ B * T - (0 : ℝ≥0)
      rw [NNReal.coe_zero, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ ht.1) ht.2) B.val_nonneg
  obtain ⟨X, hx, hd⟩ := hPic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx' : X t = x := hx
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) : ‖W s (X s)‖ ≤ L * ‖X s‖ + C :=
    (hw s hs _).trans (add_le_add (mul_le_mul_of_nonneg_left (hp' _) hL) le_rfl)
  refine ⟨X, hx', fun s hs => ?_⟩
  have hb := two_sided_control hd hv ht hs
  rw [hx'] at hb
  have hst : |s-t| ≤ T := abs_le.mpr
    ⟨by linarith [hs.1, ht.2], (sub_le_self _ ht.1).trans hs.2⟩
  have hbox : ‖X s‖ ≤ R := hb.trans (gronwallBound_mono (norm_nonneg x) hC0 hL hst)
  simpa only [W, hpid _ hbox] using hd s hs

/-- Global characteristics on a closed slab under uniform spatial Lipschitz control,
including trajectories carrying zero scalar value. -/
theorem Closed.path (h : Closed m f T θ u) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Point) :
    ∃ X, Characteristic u T X ∧ X t = x := by
  obtain ⟨X, hx, hd⟩ := h.path_deriv hL hu ht x
  exact ⟨X, ⟨HasDerivWithinAt.continuousOn hd, fun s hs =>
    (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩, hx⟩

/-- Sharp Lipschitz estimate for solution curves starting at any time, forward
or backward. Both endpoint derivatives are understood relative to the slab. -/
theorem path_distance {L : ℝ}
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖)
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (u t (X t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (u t (Y t)) (Icc 0 T) t)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖X s - Y s‖ ≤ Real.exp (L * |s-t|) * ‖X t - Y t‖ := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt (fun z => X z - Y z) (u r (X r) - u r (Y r)) (Icc 0 T) r :=
    (hX r hr).sub (hY r hr)
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖u r (X r) - u r (Y r)‖ ≤ L * ‖X r - Y r‖ + 0 := by
    rw [add_zero]
    exact hu r hr _ _
  rw [mul_comm]
  simpa only [gronwallBound_ε0] using two_sided_control hd hv ht hs

/-- A single two-parameter flow. The composition law includes reverse
intervals, so the Lipschitz estimate also applies to the inverse map. -/
theorem Closed.bilipschitz_flow (h : Closed m f T θ u) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc 0 T, ∀ x y, ‖u t x - u t y‖ ≤ L * ‖x-y‖) :
    ∃ Φ : ℝ → Point → ℝ → Point,
      (∀ t ∈ Icc 0 T, ∀ x, Characteristic u T (Φ t x) ∧ Φ t x t = x) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ x, Φ s (Φ t x s) r = Φ t x r) ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y,
        ‖Φ t x s - Φ t y s‖ ≤ Real.exp (L * |s-t|) * ‖x-y‖ := by
  choose! Φ hx hd using
    (fun (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) => h.path_deriv hL hu ht x)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro t ht x
    exact ⟨⟨HasDerivWithinAt.continuousOn (hd t ht x), fun r hr =>
      (hd t ht x r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)⟩, hx t ht x⟩
  · intro t ht s hs r hr x
    have H := path_distance hu (hd s hs (Φ t x s)) (hd t ht x) hs hr
    rw [hx s hs, sub_self, norm_zero, mul_zero] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  · intro t ht s hs x y
    simpa only [hx t ht] using path_distance hu (hd t ht x) (hd t ht y) ht hs

end LogEuler.Plane
