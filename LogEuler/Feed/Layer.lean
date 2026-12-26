/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Stages
public import LogEuler.Feed.Pressure
public import LogEuler.Feed.Contrast
public import LogEuler.Feed.Child
public import LogEuler.Feed.Descent
public import LogEuler.Feed.Spread
public import LogEuler.Feed.WingPoint

/-! Extraction of suppliers from the actual rate on a crossing particle. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


variable {A B G h : ℝ} {f : Field} {v : Point → Point} {x : Point}

theorem supply_layer (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {g : Field} {u : Point → Point} {y : Point} {R : ℝ},
      Velocity single g u → Rapid g → OddOdd g → (∀ z, |g z| ≤ A) →
      0 < y.1 → 0 < y.2 → L ≤ depth y → 1 ≤ R →
      10 * cost * A * R * depth y < coordRate y (u y) →
      Multiple g A R B y := by
  have hB := hA.trans hAB
  obtain ⟨L,hL,hdeep⟩ := deep_child hB 0
  refine ⟨L,hL,?_⟩
  intro g u y R hv hf ho h₀ hx hy hY hg hl m hm
  obtain ⟨S,he,hs,hgS⟩ := pressure hv hf ho hA h₀ hx hy hg hl hm
  refine ⟨S,he,hs,?_⟩
  intro h hh
  have hp := hgS h hh
  have ha := zero_lt_one.trans_le hA
  have hr := zero_lt_one.trans_le hg
  have hd := zero_lt_one.trans_le (hL.trans hY)
  refine ⟨hp.1,?_,?_,?_⟩
  · obtain ⟨w,b,hw,harea⟩ := broad_of_pulse hf ho hA h₀ hx hy hg hp
    let η := A * R / (1024 * depth y)
    have hη : 0 < η := by unfold η; positivity
    have hm := (wing_integral ha hη.le hd (long_pos hx) hp.1.1 hf h₀ w b).1
    refine ⟨w,b,hw,by simpa [η] using hm,by simpa using harea,?_⟩
    intro v hv'
    have hw' : v ∈ wing g w b η (depth y) ‖y‖ h := by simpa [η] using hv'
    obtain ⟨heq,h₁,h₂,he,hc⟩ := wing_child ho hx hy hη hp.1 hw hw'
    have hm' : 1 / (2048 * depth y) ≤ |g (w+v)| := by
      apply le_trans _ heq.le
      unfold η
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hd,mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le hA hg) hd.le]
    refine ⟨h₁,h₂,?_,?_⟩
    · apply abs_pos.mp
      rw [he]
      exact hη.trans heq
    · rw [he]
      simpa using hdeep _ _ _ hY (lt_min h₁ h₂) hc hm' ((h₀ (w+v)).trans hAB)
  · rw [←sliceV_trans hp.1.1]
    simpa using hp.2
  obtain ⟨p,q,hpq⟩ := pair_of_pulse hf ho hA h₀ hx hy hg hp
  obtain ⟨z,hz,hz',hu,hw,heq,hmn⟩ := pair_child ho hx hy (by positivity) hp.1 hpq
  have hge : A * R / (2048 * depth y) ≤ |g z| := by
    refine le_trans (le_of_eq ?_) hz'
    ring
  have hlo : 1 / (2048 * depth y) ≤ |g z| :=
    (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hA hg)
      (by positivity)).trans hge
  have hm' := hdeep _ _ _ hY (lt_min hu hw) hmn hlo ((h₀ z).trans hAB)
  refine ⟨p,q,by simpa using hpq,z,hz,by simpa using hge,heq,hu,hw,?_,?_⟩
  · apply abs_pos.mp
    rw [heq]
    exact lt_of_lt_of_le (by positivity) hlo
  · rw [heq]
    simpa using hm'

theorem rate_large {H D R : ℝ} (hA : 1 ≤ A) (hH : 0 < H) (hr : 0 < R)
    (hd : 2 * H ≤ 5 * (R * D)) :
    10 * cost * A * (coefficient A 1 / (8 * R)) * H < D := by
  have ha := zero_lt_one.trans_le hA
  have hc := cost_pos
  have hh : cost * A * (2 * ((1:ℕ):ℝ) + 3) * coefficient A 1 = 1 :=
    mul_inv_cancel₀ (by positivity)
  norm_num at hh
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [show R * (10 * cost * A * (coefficient A 1 / (8 * R)) * H) =
    1/4 * (cost * A * 5 * coefficient A 1) * H by field_simp; ring,hh]
  linarith only [hH,hd]

end LogEuler.Plane.Feed
