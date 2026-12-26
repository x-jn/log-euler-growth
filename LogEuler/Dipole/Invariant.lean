/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Dipole.Bilinear
public import LogEuler.Dipole.Observe
public import LogEuler.Dipole.Vel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Conservation of vertical impulse and the stream energy on smooth slabs. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Dipole
open Saddle Steady

variable {f g : Field} {θ : History} {u : Wind} {Φ : Flow} {T t s : ℝ} {K : Set Point}

private theorem slice_test (h : Closed single f T θ u) (hk : IsCompact K)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, θ t x ≠ 0 → x ∈ K) (ht : t ∈ Icc 0 T) :
    Test (θ t) :=
  ⟨(h.rapid_at ht).1,HasCompactSupport.of_support_subset_isCompact hk
    (fun x hx => hs t ht x hx)⟩

private theorem velocity_eq (h : Closed single f T θ u) (ht : t ∈ Icc 0 T) :
    u t = vel (θ t) :=
  funext fun x => (h.2.2.2.2.2 t ht).2.1.single_kernel (h.rapid_at ht) x

private theorem difference_off (hs : ∀ t ∈ Icc 0 T, ∀ x, θ t x ≠ 0 → x ∈ K)
    (ht : t ∈ Icc 0 T) (hs' : s ∈ Icc 0 T) (x : Point) (hx : x ∉ K) :
    (θ t - θ s) x = 0 := by
  have hz (r : ℝ) (hr : r ∈ Icc 0 T) : θ r x = 0 := by
    by_contra hn
    exact hx (hs r hr x hn)
  rw [Pi.sub_apply,hz _ ht,hz _ hs',sub_zero]

private theorem time_bound (h : Closed single f T θ u) (hk : IsCompact K)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, θ t x ≠ 0 → x ∈ K) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |(θ t - θ s) x| ≤ C * |t-s| := by
  obtain ⟨G,hG,hgrad⟩ := h.gradient_bound
  obtain ⟨V,hV⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    (h.2.2.2.1.continuousOn.mono (prod_mono (Subset.refl _) (subset_univ K)))
  refine ⟨G * |V|,?_⟩
  intro t ht s hs' x
  by_cases hx : x ∈ K
  · let D := fun r => -(fderiv ℝ (θ r) x (u r x))
    have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivWithinAt (fun q => θ q x) (D r) (Icc 0 T) r :=
      (h.2.2.2.2.2 r hr).2.2 x
    have hb (r : ℝ) (hr : r ∈ Icc 0 T) : ‖D r‖ ≤ G * |V| := by
      unfold D
      rw [norm_neg]
      exact ((fderiv ℝ (θ r) x).le_opNorm (u r x)).trans
        (mul_le_mul (hgrad r hr x) ((hV (r,x) ⟨hr,hx⟩).trans (le_abs_self _))
          (norm_nonneg _) hG.le)
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs' ht
  · rw [difference_off hs ht hs' x hx,abs_zero]
    positivity

private theorem S_size {B : ℝ} (hk : IsCompact K) (hg : Test g)
    (hs : ∀ x, x ∉ K → g x = 0) (hb : ∀ x, |g x| ≤ B) :
    |S g g| ≤ B^2 * volume.real K := by
  have hz (x : Point) (hx : x ∉ K) : g x * stream g x = 0 := by rw [hs x hx, zero_mul]
  rw [S,← Real.norm_eq_abs,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun x _ => ?_)
  rw [Real.norm_eq_abs,abs_mul,pow_two]
  exact mul_le_mul (hb x) (hg.stream_abs hb x) (abs_nonneg _) ((abs_nonneg _).trans (hb x))

/-- Polarization gives a genuinely second-order error, uniformly through
both time endpoints. The support factor belongs to the whole slab. -/
private theorem quadratic (h : Closed single f T θ u) (hk : IsCompact K)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, θ t x ≠ 0 → x ∈ K) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      |S (θ t - θ s) (θ t - θ s)| ≤ C * |t-s|^2 := by
  obtain ⟨B,hB⟩ := time_bound h hk hs
  refine ⟨B^2 * volume.real K,?_⟩
  intro t ht s hs'
  have htest := (slice_test h hk hs ht).sub (slice_test h hk hs hs')
  exact (S_size hk htest (difference_off hs ht hs') (hB t ht s hs')).trans_eq (by ring)

private theorem flat_of_quadratic {F : ℝ → ℝ} {C : ℝ} (hz : F s = 0)
    (hb : ∀ t ∈ Icc 0 T, |F t| ≤ C * |t-s|^2) : HasDerivWithinAt F 0 (Icc 0 T) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : ContinuousWithinAt (fun t : ℝ => C * |t-s|) (Icc 0 T) s := by fun_prop
  have hnear : ∀ᶠ t in 𝓝[Icc 0 T] s, C * |t-s| < ε :=
    hc.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [self_mem_nhdsWithin,hnear] with t ht ht'
  simp only [hz,sub_zero,smul_zero,Real.norm_eq_abs]
  apply (hb t ht).trans
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _)

private theorem diagonal_flat (h : Closed single f T θ u) (hk : IsCompact K)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, θ t x ≠ 0 → x ∈ K)
    (hs' : s ∈ Icc 0 T)
    (hd : HasDerivWithinAt (fun t => S (θ t) (θ s)) 0 (Icc 0 T) s) :
    HasDerivWithinAt (fun t => S (θ t) (θ t)) 0 (Icc 0 T) s := by
  obtain ⟨C,hC⟩ := quadratic h hk hs
  let F := fun t => S (θ t - θ s) (θ t - θ s)
  have hr : HasDerivWithinAt F 0 (Icc 0 T) s :=
    flat_of_quadratic (by simp [F,S]) (fun t ht => hC t ht s hs')
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      S (θ t) (θ t) = 2 * S (θ t) (θ s) - S (θ s) (θ s) + F t := by
    have h₁ := slice_test h hk hs ht
    have h₂ := slice_test h hk hs hs'
    unfold F
    rw [S_sub_left h₁ h₂ (h₁.sub h₂), S_sub_right h₁ h₁ h₂, S_sub_right h₂ h₁ h₂,
      S_comm h₂ h₁]
    ring
  have hsum := ((hd.const_mul 2).sub_const (S (θ s) (θ s))).add hr
  rw [mul_zero,add_zero] at hsum
  exact hsum.congr he (he s hs')

private theorem fixed_of_flat {F : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt F 0 (Icc 0 T) s)
    (ht : t ∈ Icc 0 T) : F t = F 0 := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hb := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) hd (C := 0) (fun _ _ => (norm_zero (E := ℝ)).le) h₀ ht
  rw [zero_mul] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

theorem Test.stream_C1 (hf : Test f) : ContDiff ℝ 1 (stream f) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun x => unrot (vel f x),unrot.continuous.comp hf.vel_continuous,hf.stream_deriv⟩

private theorem observe_theta (h : Closed single f T θ u) (hf : Tracks u T Φ)
    (hv : Area Φ T) (hc : HasCompactSupport f) (g : Field) (hg : ContDiff ℝ 1 g)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => ∫ z, θ r z * g z)
      (∫ z, θ t z * fderiv ℝ g z (vel (θ t) z)) (Icc 0 T) t := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have hinit : HasCompactSupport (θ 0) := by rw [h.2.1]; exact hc
  have hr (s : ℝ) (hs : s ∈ Icc 0 T) (z : Point) : θ s (Φ 0 z s) = θ 0 z := by
    obtain ⟨hpath,hstart⟩ := hf.1 0 h₀ z
    rw [h.conserved hpath hs,hstart,h.2.1]
  have hd := observe h hf hv hinit (h.rapid_at h₀).1.continuous hr g hg ht
  rw [velocity_eq h ht] at hd
  exact hd

/-- The vertical coordinate is unbounded but all transported slices have
compact support. The derivative cancels by antisymmetry of the velocity kernel. -/
theorem moment_fixed (h : Closed single f T θ u) (hf : Tracks u T Φ) (hv : Area Φ T)
    (hc : HasCompactSupport f) (ht : t ∈ Icc 0 T) : impulse (θ t) = impulse f := by
  obtain ⟨K,hk,hs⟩ := pull_bound h hf hc
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => impulse (θ s)) 0 (Icc 0 T) r := by
    have htest := slice_test h hk hs hr
    have hobs := observe_theta h hf hv hc Prod.snd contDiff_snd hr
    have he : (∫ z, θ r z * fderiv ℝ Prod.snd z (vel (θ r) z)) = 0 := by
      simp_rw [fderiv_snd]
      exact vel_skew_snd htest
    rw [he] at hobs
    have eq (s : ℝ) : impulse (θ s) = ∫ z, θ s z * z.2 :=
      integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    exact hobs.congr (fun s _ => eq s) (eq r)
  simpa only [h.2.1] using fixed_of_flat hd ht

/-- Freeze the stream at the observation time. Its differential annihilates
the true velocity there. Polarization accounts for the other time dependence. -/
theorem hamiltonian (h : Closed single f T θ u) (hf : Tracks u T Φ) (hv : Area Φ T)
    (hc : HasCompactSupport f) (ht : t ∈ Icc 0 T) : S (θ t) (θ t) = S f f := by
  obtain ⟨K,hk,hs⟩ := pull_bound h hf hc
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => S (θ s) (θ s)) 0 (Icc 0 T) r := by
    apply diagonal_flat h hk hs hr
    have htest := slice_test h hk hs hr
    have hobs := observe_theta h hf hv hc (stream (θ r)) htest.stream_C1 hr
    have he (z : Point) : fderiv ℝ (stream (θ r)) z (vel (θ r) z) = 0 := by
      rw [(htest.stream_deriv z).fderiv,unrot_apply,mul_comm,sub_self]
    simp only [he,mul_zero,integral_zero] at hobs
    exact hobs
  simpa only [h.2.1] using fixed_of_flat hd ht

private theorem pair_moment (hf : Test f) : impulse (pair f) = 2 * impulse f := by
  change impulse (f-refl f) = _
  have he : impulse (f-refl f) = impulse f - impulse (refl f) := by
    simp only [impulse, Pi.sub_apply, mul_sub,
      integral_sub hf.integrable_impulse hf.refl.integrable_impulse]
  rw [he,impulse_refl]
  ring

/-- If the two signed snapshots are reflected pairs, their component
functionals coincide without a separate transport law for that lobe. -/
theorem pair_invariants (h : Closed single (pair f) T θ u) (hf : Tracks u T Φ)
    (hv : Area Φ T) (h₁ : Test f) (h₂ : Test g) (ht : t ∈ Icc 0 T) (he : θ t = pair g) :
    impulse g = impulse f ∧ energy g = energy f := by
  have hI := moment_fixed h hf hv h₁.pair.cpt ht
  have hS := hamiltonian h hf hv h₁.pair.cpt ht
  rw [he,pair_moment h₂,pair_moment h₁] at hI
  rw [he,S_pair h₂,S_pair h₁] at hS
  exact ⟨mul_left_cancel₀ two_ne_zero hI,mul_left_cancel₀ two_ne_zero hS⟩

end LogEuler.Plane.Dipole
