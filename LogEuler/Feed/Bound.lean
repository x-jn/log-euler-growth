/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.ChargeSum
public import LogEuler.Feed.Charge
public import LogEuler.Feed.Envelope
public import LogEuler.Feed.Series

/-! A uniform bound on absolute mixed pressure from the selected scalar. -/
@[expose] public section
noncomputable section
open Real
namespace LogEuler.Plane.Feed

/-- The number of active layers may depend on the scalar gradient.
Their total charge is bounded using only the amplitude and the depth parameter. -/
theorem quiet_bound_explicit {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D)
    {f : Field} (hf : Rapid f) (ho : OddOdd f) (ha : ∀ z, |f z| ≤ B) :
    Measurable (quiet f B D) ∧
      BoundedCharge (quiet f B D) (201 * D^2 * B * (4 * logConst)) := by
  obtain ⟨hm, J, hJ⟩ := envelope hf ho hB hD ha
  let L := fun j : ℕ => D * ((j:ℝ)+2)^2
  let b := fun j : ℕ => B * exp (-(j:ℝ))
  let C := fun j : ℕ => 4 * logConst * (1 + L j)^2
  have hb (j : ℕ) : 0 ≤ b j := mul_nonneg (zero_le_one.trans hB) (exp_pos _).le
  have hc (j : ℕ) : BoundedCharge (ramp (L j)) (C j) :=
    ramp_charge (mul_nonneg (zero_le_one.trans hD) (sq_nonneg _))
  have hdom (x : Point) :
      |quiet f B D x| ≤ ∑ j ∈ Finset.range (J+1), b j * ramp (L j) x := by
    refine (hJ x).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hs := sum_charge (J := J) (F := fun j => ramp (L j)) hb hc hm hdom
  refine ⟨hm, hs.1, hs.2.1, hs.2.2.trans ?_⟩
  calc
    _ = (∑ j ∈ Finset.range (J+1), exp (-(j:ℝ)) * (1 + L j)^2) * B * (4 * logConst) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold b C
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (layer_bound hD (J+1)) (zero_le_one.trans hB))
      (mul_nonneg (by norm_num) logConst_pos.le)

theorem quiet_bound : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f : Field}, Rapid f → OddOdd f → (∀ z, |f z| ≤ B) →
      Measurable (quiet f B 1) ∧ BoundedCharge (quiet f B 1) C := by
  intro B hB
  refine ⟨201 * B * (4 * logConst), by unfold logConst; positivity, ?_⟩
  intro f hf ho ha
  simpa only [one_pow, mul_one] using quiet_bound_explicit hB le_rfl hf ho ha

end LogEuler.Plane.Feed
