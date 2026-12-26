/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Single

/-! Transfer of the local construction to other integrable convolution kernels. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LogEuler.Plane

variable {K : Picard.Kernel} {m : ℝ → ℝ}

def Represents (K : Picard.Kernel) (m : ℝ → ℝ) : Prop :=
  ∀ f : Field, Rapid f → Velocity m f (fun x => ∫ z, f (x-z) • K z)

theorem Velocity.by_kernel {f : Field} {u : Point → Point} (hv : Velocity m f u)
    (hf : Rapid f) (hk : Represents K m) (x : Point) : u x = ∫ z, f (x-z) • K z :=
  (hv.2.2 x).2.trans ((hk f hf).2.2 x).2.symm

theorem Rapid.kernel_pair {f : Field} (hf : Rapid f) (hi : Integrable K) (x : Point) :
    Integrable (fun z => f (x-z) • K z) := by
  obtain ⟨C,h⟩ := hf.2 0 0
  have hc : Continuous (fun z => f (x-z)) := hf.1.continuous.comp (continuous_const.sub continuous_id)
  exact hi.bdd_smul C hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h (x-z))

theorem Represents.velocityBound (hk : Represents K m) (hi : Integrable K) : VelocityBound m := by
  refine ⟨max 1 (Picard.size K), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f g u v hf hg hu hv A hA h x
  rw [hu.by_kernel hf hk, hv.by_kernel hg hk,
    ← integral_sub (hf.kernel_pair hi x) (hg.kernel_pair hi x)]
  calc
    _ ≤ ∫ z, A * ‖K z‖ := by
      refine norm_integral_le_of_norm_le (hi.norm.const_mul A) ?_
      filter_upwards with z
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,mul_comm A]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA

theorem Represents.lifespan (hk : Represents K m) (hi : Integrable K) : Lifespan m := by
  refine ⟨max 1 (Picard.size K),le_max_left _ _,fun M hM f hf h0 hD => ?_⟩
  have h1 := (le_max_left _ _).trans hM
  have hm := zero_lt_one.trans_le h1
  have h := Picard.ready_standard hi h1 ((le_max_right _ _).trans hM) hf h0 hD
  exact Picard.solve h hk (by positivity) (one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_right (by norm_num) (by positivity)))

theorem Represents.localTheory (hk : Represents K m) (hi : Integrable K) : Local m :=
  (hk.lifespan hi).localTheory (unique_of_velocityBound (hk.velocityBound hi))

end LogEuler.Plane
