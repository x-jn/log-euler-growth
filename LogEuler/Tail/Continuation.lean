/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Tail.Existence
public import LogEuler.Tail.Uniqueness
public import LogEuler.Tail.Displacement
public import LogEuler.Tail.Scalar
public import LogEuler.Laplace.Estimate

/-!
# Continuation for kernels with nonintegrable tails

The local construction uses weighted first derivatives. The continuation
test uses only the unweighted derivative via the displacement estimate.
-/
@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace LogEuler.Plane

def Continues (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ {B : ℝ}, (∀ r ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) →
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r

variable {m P : ℝ → ℝ} {f : Field} {T S : ℝ} {θ : History} {u : ℝ → Point → Point}

namespace Picard.Tail
variable {K : Kernel} {M A : ℝ}

theorem local_of_kernel (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m) :
    Local m := by
  refine ⟨unique_of_kernel hk hM hr, fun f hf => ?_⟩
  obtain ⟨B,hB,hf'⟩ := bound_exists hf
  exact ⟨_,exist_weighted hk hr (hM.trans (le_max_left M B))
    (le_max_left _ _) hf (hf'.mono (le_max_right _ _))⟩

/-- For each fixed datum, a gradient bound controls velocity distortion.
The coefficient may depend on any conserved size of the datum. -/
def SlabLip (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {A : ℝ}, 0 < A → FieldBound f A → ∀ B : ℝ, ∃ L : ℝ, 0 ≤ L ∧
  ∀ {S : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f S θ u →
    (∀ r ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) →
      ∀ r ∈ Icc 0 S, ∀ x y, ‖u r x - u r y‖ ≤ L * ‖x-y‖

theorem slabLip_of_lip (he : LipEstimate m P) : SlabLip m := by
  intro f A hA hf B
  obtain ⟨C,_,hC⟩ := he
  let U := max 1 (B/A)
  let L := max 0 (C*A*P (1+log U))
  have hL : 0 ≤ L := le_max_left _ _
  have hU : B ≤ A*U := by
    rw [mul_comm, ← div_le_iff₀ hA]
    exact le_max_right _ _
  have hfa : ∀ z, |f z| ≤ A := fun z =>
    (hf.1 z).trans (mul_le_of_le_one_right hA.le (weight_le_one _))
  refine ⟨L,hL,?_⟩
  intro S θ u h hb r hr' x y
  exact (hC (h.2.2.2.2.2 r hr').2.1 (h.rapid_at hr') A U hA (le_max_left _ _)
      ((h.bound_iff hr' hA.le).mpr hfa) (fun z => (hb r hr' z).trans hU) x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem uniform_bound (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m)
    (he : SlabLip m) (hA : 0 < A) (hf : FieldBound f A) (T B : ℝ) :
    ∃ D : ℝ, ∀ {S : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f S θ u → S ≤ T →
    (∀ r ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) →
      ∀ r ∈ Icc 0 S, FieldBound (θ r) D := by
  obtain ⟨L,hL,hv⟩ := he hA hf B
  let R := exp (16*A*M*T)
  refine ⟨A * (1+R)^4 * exp (L*T),?_⟩
  intro S θ u h hST hb t ht
  have htT := ht.2.trans hST
  have hu := hv h hb
  have hM' := zero_lt_one.trans_le hM
  have hd (X : ℝ → Point) (hx : Characteristic u S X) : ‖X t - X 0‖ ≤ R :=
    (displacement_exp h hk hM hr hA hf ht X hx).trans
      ((sub_le_self _ zero_le_one).trans <| exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htT (by positivity)))
  exact (field_bound_of_flow_sharp h hA hf ht hL hu hd).mono
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hL))
      (by positivity))

theorem continue_of_slabLip (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m)
    (he : SlabLip m) : Continues m := by
  intro f T θ u ht hs B hb
  have hu := unique_of_kernel hk hM hr
  obtain ⟨S, hS, hST⟩ := exists_between ht
  have hh := hs S ⟨hS, hST⟩
  have hf : Rapid f := hh.2.1 ▸ hh.rapid_at (t := 0) ⟨le_rfl, hS.le⟩
  obtain ⟨A,hA,hf'⟩ := bound_exists hf
  obtain ⟨D,hD⟩ := uniform_bound hk hM hr he (zero_lt_one.trans_le hA) hf' T B
  let N := max M D
  have hn : M ≤ N := le_max_left _ _
  have hp := zero_lt_one.trans_le (hM.trans hn)
  let d := 1 / (16384*N^2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r, h₁, h₂⟩ := exists_between (max_lt ht (sub_lt_self T hd))
  have hr0 := (max_lt_iff.mp h₁).1
  have hgt : T < r + d := by linarith [(max_lt_iff.mp h₁).2]
  obtain ⟨S',hrS,hST'⟩ := exists_between h₂
  have h := hs S' ⟨hr0.trans hrS, hST'⟩
  have hrt : r ∈ Icc 0 S' := ⟨hr0.le, hrS.le⟩
  have hf'' := hD h hST'.le (fun s ht' => hb s ⟨ht'.1,ht'.2.trans_lt hST'⟩) r hrt
  obtain ⟨η,v,hv⟩ := exist_weighted hk hr (hM.trans hn) hn (h.rapid_at hrt)
    (hf''.mono (le_max_right _ _))
  obtain ⟨ψ,w,hw,-⟩ := h.restart hu hr0.le hrS (hST'.trans hgt).le hv
  refine ⟨_,hgt,ψ,w,hw,fun t ht' => ?_⟩
  obtain ⟨R, htR,hRT⟩ := exists_between ht'.2
  exact hu.agree hw (hs R ⟨ht'.1.trans_lt htR,hRT⟩)
    ⟨ht'.1,(ht'.2.trans hgt).le⟩ ⟨ht'.1,htR.le⟩

theorem continue_of_kernel (hk : KernelBound K M) (hM : 1 ≤ M) (hr : Represents K m)
    (he : LipEstimate m P) : Continues m :=
  continue_of_slabLip hk hM hr (slabLip_of_lip he)

end Picard.Tail

theorem Continues.maximal (hc : Continues m) (hl : Local m) (hf : Rapid f)
    (hn : ¬ ∃ θ u, ∀ S : ℝ, 0 < S → Closed m f S θ u) :
    ∃ T : ℝ, 0 < T ∧ ∃ θ u, (∀ S ∈ Ioo 0 T, Closed m f S θ u) ∧
      (¬ ∃ η v, Closed m f T η v) ∧
      ∀ M : ℝ, ∃ t ∈ Ico 0 T, ∃ x, M < ‖fderiv ℝ (θ t) x‖ := by
  have hu := hl.1
  let D : Set ℝ := {s | ∃ ψ w, Closed m f s ψ w}
  obtain ⟨θ, u, h⟩ := hu.compatible_history f
  obtain ⟨R, ψ, w, hR⟩ := hl.2 f hf
  have hr : R ∈ D := ⟨ψ, w, hR⟩
  have hd : D.Nonempty := ⟨R, hr⟩
  have hb : BddAbove D := by
    by_contra h'
    apply hn
    refine ⟨θ, u, fun S hs => ?_⟩
    obtain ⟨S', hs', hss'⟩ := not_bddAbove_iff.mp h' S
    exact (h _ hs').restrict hs hss'.le
  let T := sSup D
  have ht : 0 < T := hR.1.trans_le (le_csSup hb hr)
  have hs : ∀ S ∈ Ioo 0 T, Closed m f S θ u := by
    intro S hS
    obtain ⟨S', hs', hss'⟩ := exists_lt_of_lt_csSup hd hS.2
    exact (h _ hs').restrict hS.1 hss'.le
  have he : ¬ ∃ η v, Closed m f T η v := by
    rintro ⟨η, v, hv⟩
    obtain ⟨B, -, hb'⟩ := hv.gradient_bound
    obtain ⟨E, hE, ζ, z, hz, -⟩ := hc ht (fun _ h' => hv.restrict h'.1 h'.2.le)
      (fun r hr' => hb' r ⟨hr'.1,hr'.2.le⟩)
    exact hE.not_ge (le_csSup hb (show E ∈ D from ⟨ζ, z, hz⟩))
  refine ⟨T, ht, θ, u, hs, he, fun M => ?_⟩
  by_contra! hM
  obtain ⟨E, hE, ζ, z, hz, -⟩ := hc ht hs hM
  exact he ⟨ζ, z, hz.restrict ht hE.le⟩

theorem Continues.alternative (hc : Continues m) (hl : Local m) :
    ¬ Regular m ↔ Breakdown m := by
  refine ⟨fun h => ?_, Breakdown.not_regular⟩
  obtain ⟨f, h'⟩ := not_forall.mp h
  obtain ⟨hf, hn⟩ := not_imp.mp h'
  exact ⟨f, hf, hc.maximal hl hf hn⟩

end LogEuler.Plane
