/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Pulse

/-! Cost of a small signed contribution on every intermediate scale. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


variable {x p : Point} {A G : ℝ}

private theorem outer_freq (hx : 0 < x.1) (hy : 0 < x.2) :
    (min x.1 x.2)⁻¹ ≤ freq x (depth x) := by
  have hd := lt_min hx hy
  have hl := long_pos hx
  apply le_max_of_le_right
  apply le_min _ le_rfl
  rw [le_div_iff₀ hl, inv_mul_eq_div, ← log_le_iff_le_exp (div_pos hl hd),
    log_div hl.ne' hd.ne']
  have hr : ‖x‖ = max x.1 x.2 := by
    simp [Prod.norm_def, abs_of_pos hx, abs_of_pos hy]
  have h1 := log_le_log hx (show x.1 ≤ 1+x.1 by linarith)
  have h2 := log_le_log hy (show x.2 ≤ 1+x.2 by linarith)
  have h3 := log_nonneg (show 1 ≤ 1+x.1 by linarith)
  have h4 := log_nonneg (show 1 ≤ 1+x.2 by linarith)
  simp only [hr, depth, Nat.cast_ofNat]
  rcases le_total x.1 x.2 with h|h
  · rw [max_eq_right h,min_eq_left h]
    linarith only [h2,h3]
  · rw [max_eq_left h,min_eq_right h]
    linarith only [h1,h4]

private theorem base_window (hx : 0 < x.1) (hy : 0 < x.2) (hg : 1 ≤ G) (_hp : p ∈ mixDomain)
    (hb : Band x G (p.1 * p.2)) :
    heatWindow (freq x (depth x)) ‖x‖ p = exp (-p.2) / (p.1 * p.2) ∧
    exp (-p.2) / (p.1 * p.2) * (√(p.1 * p.2) / ‖x‖) ≤ heatWindow (freq x 1) ‖x‖ p := by
  have hr := sqrt_pos.mpr hb.1
  have hl := long_pos hx
  have he : √(p.1 * p.2) ≤ ‖x‖ := hb.2.2.1.trans
    (div_le_self hl.le (one_le_exp_iff.mpr (zero_le_one.trans hg)))
  have hd := lt_min hx hy
  have ha : 1 ≤ freq x (depth x) * √(p.1 * p.2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (outer_freq hx hy) hr.le)
    rw [inv_mul_eq_div,one_le_div hd]
    exact hb.2.1
  simp only [heatWindow,min_eq_left ((one_le_div hr).mpr he)]
  constructor
  · rw [min_eq_right ha,mul_one]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ((div_le_one hl).mpr he))
    (div_nonneg (exp_pos _).le hb.1.le)
  rw [div_le_iff₀ hl, mul_right_comm,mul_comm _ (√(p.1 * p.2))]
  exact le_mul_of_one_le_right hr.le (freq_len hx hy le_rfl)

theorem middle (hx : 0 < x.1) (hy : 0 < x.2) (hA : 1 ≤ A) (hg : 1 ≤ G) :
    ∃ F : Point → ℝ, IntegrableOn F mixDomain ∧ (∀ p ∈ mixDomain, 0 ≤ F p) ∧
      (∫ p in mixDomain, F p) ≤ 65600 * exp 1 * A * G * depth x ∧
      ∀ p ∈ mixDomain, Band x G (p.1 * p.2) →
        exp (-p.2) / (p.1*p.2) *
          (A * G / depth x + 1024 * A * √(p.1*p.2) / ‖x‖) ≤ F p := by
  have h₀ := zero_lt_one.trans_le hA
  have h₁ := zero_lt_one.trans_le hg
  have hl := long_pos hx
  have hd := (depth_bounds hx hy).1
  have hh := zero_lt_one.trans_le hd
  let W (g : ℝ) := heatWindow (freq x g) ‖x‖
  have hi (g : ℝ) : IntegrableOn (W g) mixDomain :=
    heatWindow_integrable (zero_lt_one.trans_le (freq_one _ _)) hl
  have hn (g : ℝ) (p : Point) (hp : p ∈ mixDomain) : 0 ≤ W g p := by
    have hm := zero_lt_one.trans_le (freq_one x g)
    have h₃ : 0 < p.1 := hp.1.1
    have h₄ : 0 < p.2 := hp.2
    unfold W heatWindow
    positivity
  have hb (g : ℝ) (hg' : 1 ≤ g) :
      (∫ p in mixDomain, W g p) ≤ 64 * exp 1 * g * depth x := by
    refine (heat_window_bound (freq_one x g) hl (freq_len hx hy hg')).trans ?_
    rw [mul_assoc (32 * exp 1)]
    exact (mul_le_mul_of_nonneg_left (freq_bound hx hy hg') (by positivity :
      0 ≤ 32 * exp 1)).trans_eq (by ring)
  let F (p : Point) := A * G / depth x * W (depth x) p
  let E (p : Point) := 1024 * A * W 1 p
  have hF : IntegrableOn F mixDomain := (hi _).integrable.const_mul _
  have hE : IntegrableOn E mixDomain := (hi _).integrable.const_mul _
  refine ⟨fun p => F p + E p,hF.add hE,fun p hp =>
    add_nonneg (mul_nonneg (by positivity) (hn _ p hp))
      (mul_nonneg (by positivity) (hn _ p hp)),?_,?_⟩
  · rw [integral_add hF hE]
    unfold F E
    rw [integral_const_mul,integral_const_mul]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (hb _ hd) (by positivity : 0 ≤ A * G / depth x))
      (mul_le_mul_of_nonneg_left (hb _ le_rfl) (by positivity : 0 ≤ 1024 * A))).trans ?_
    have hr : A * G / depth x * (64 * exp 1 * depth x * depth x) =
        64 * exp 1 * A * G * depth x := by field_simp
    rw [hr]
    linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ exp 1 * A * depth x)]
  intro p hp hw
  obtain ⟨he,he'⟩ := base_window hx hy hg hp hw
  simp only [F,E,W,he]
  rw [mul_add, mul_comm _ (A * G / _)]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1024 * A))
  exact le_of_eq (by ring)

end LogEuler.Plane.Feed
