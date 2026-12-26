/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Middle
public import LogEuler.Feed.Coarse
public import LogEuler.Feed.Many
public import LogEuler.Feed.Bridge

/-! A large actual depth rate requires a proportional number of distinct signed scales. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


variable {f : Field} {x : Point} {A G : ℝ} {v : Point → Point}

private theorem band_bounds (hx : 0 < x.1) (hy : 0 < x.2) {h : ℝ}
    (hb : Band x G h) : 0 < h ∧ √h ≤ 1 ∧ 1 - log (√h) ≤ depth x := by
  refine ⟨hb.1,hb.2.2.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))),?_⟩
  exact (sub_le_sub_left (log_le_log (lt_min hx hy) hb.2.1) 1).trans (depth_bounds hx hy).2.2

private theorem kernel_ceiling (hf : Rapid f) (ho : OddOdd f) (hA : 1 ≤ A)
    (h₀ : ∀ z, |f z| ≤ A) (hx : 0 < x.1) (hy : 0 < x.2)
    {p : Point} (hp : p ∈ mixDomain) :
    -(exp (-p.2) * ratio x (sliceV f (p.1*p.2) x)) ≤
        256 * A * heatWindow (freq x (depth x)) ‖x‖ p ∧
    -(exp (-p.2) * ratio x (sliceV f (p.1*p.2) x)) ≤
        256 * A * (exp (-p.2) / (p.1*p.2)) := by
  have hh : 0 < p.1*p.2 := mul_pos hp.1.1 hp.2
  have h' := one_window hf ho hA h₀ hh (depth_bounds hx hy).1 hx hy (automatic hx hy _)
  have h'' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h') (exp_pos (-p.2)).le
  rw [mul_neg] at h''
  have ha := zero_lt_one.trans_le hA
  refine ⟨h''.trans_eq (by unfold heatWindow; ring),h''.trans ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)) (exp_pos _).le) ?_
  exact le_of_eq (by ring)

theorem pressure (hv : Velocity single f v) (hf : Rapid f) (ho : OddOdd f) (hA : 1 ≤ A)
    (h₀ : ∀ z, |f z| ≤ A) (hx : 0 < x.1) (hy : 0 < x.2)
    (hg : 1 ≤ G) (hlarge : 10 * cost * A * G * depth x < coordRate x (v x))
    {n : ℕ} (hn : (n:ℝ) ≤ G) :
    ∃ S : Finset ℝ, S.card = n ∧ Separated S ∧ ∀ h ∈ S, Pulse f x A G h := by
  have hh := (depth_bounds hx hy).1
  have ha := zero_lt_one.trans_le hA
  have hd := zero_lt_one.trans_le hh
  have hg' := zero_lt_one.trans_le hg
  refine many (P := Pulse f x A G) (fun _ h => h.1.1) n ?_
  intro S hS _ hs
  by_contra! hbad
  obtain ⟨F,hF,hF',hFI,hfb⟩ := coarse_224 hx hy hg
  obtain ⟨E,hE,hE',hEI,heb⟩ := middle hx hy hA hg
  obtain ⟨Q,hQ,hQ',hQI,hqb⟩ := scale_union (S := S) hh
    (fun h hs' => band_bounds hx hy (hs h hs').1)
  let L (p : Point) := 256 * A * (F p + Q p) + E p
  have he : IntegrableOn L mixDomain :=
    (((hF.add hQ).integrable.const_mul _).add hE.integrable)
  have hc : (∫ p in mixDomain, L p) ≤ 139328 * exp 1 * A * G * depth x := by
    have hl : (S.card:ℝ) ≤ G := le_trans (by exact_mod_cast hS.le) hn
    have hq := hQI.trans (mul_le_mul_of_nonneg_right hl (by positivity))
    unfold L
    have hi : IntegrableOn (fun p => F p + Q p) mixDomain := hF.add hQ
    rw [integral_add (hi.integrable.const_mul (256 * A)) hE.integrable,
      integral_const_mul,integral_add hF.integrable hQ.integrable]
    exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hFI hq)
      (by positivity : 0 ≤ 256 * A)) hEI).trans_eq (by ring)
  apply hlarge.not_ge
  refine le_trans (from_ceiling hv hf hA h₀ hx hy hg he hc ?_) ?_
  · intro p hp
    have hP := hE' p hp
    have hL := hF' p hp
    have hR := hQ' p hp
    have hB := kernel_ceiling hf ho hA h₀ hx hy hp
    by_cases hb : Band x G (p.1*p.2)
    · by_cases hw : Pulse f x A G (p.1*p.2)
      · obtain ⟨r,hr,h₁,h₂⟩ := hbad _ hw
        exact hB.2.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_of_le hL (hqb p hp r hr h₁ h₂)) (by positivity)) hP)
      · have hh : 0 < p.1 * p.2 := hb.1
        have hl : -(p.1*p.2 * ratio x (sliceV f (p.1*p.2) x)) ≤
            A * G / depth x + 1024 * A * √(p.1*p.2) / ‖x‖ :=
          (lt_of_not_ge (fun h => hw ⟨hb,h⟩)).le
        refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (heb p hp hb))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
          (by positivity : 0 ≤ exp (-p.2)/(p.1*p.2)))
        exact le_of_eq (by rw [mul_neg, ← mul_assoc, div_mul_cancel₀ _ hh.ne'])
    · exact hB.1.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        ((hfb p hp hb).trans (le_add_of_nonneg_right hR)) (by positivity)) hP)
  · unfold cost rateConst
    linarith only [show 0 < exp 1 * A * G * depth x by positivity,
      show 0 ≤ √π * A * G * depth x by positivity]

end LogEuler.Plane.Feed
