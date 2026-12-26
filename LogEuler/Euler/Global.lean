/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Euler.Kernel
public import LogEuler.Euler.Lip
public import LogEuler.Conservation
public import LogEuler.Osgood
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The endpoint exponent zero. Low frequencies here require a conserved
integral in addition to the transported essential supremum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace LogEuler.Plane

open Picard.Tail

private theorem euler_slabLip : SlabLip (doublePower 0) := by
  obtain ⟨C,hC,h⟩ := euler_lip euler_law
  intro f A hA hf B
  let D := max A (∫ z, |f z|)
  let M := max 1 (B/D)
  have hd : A ≤ D := le_max_left _ _
  have hD := hA.trans_le hd
  have hM : 1 ≤ M := le_max_left _ _
  have hh : B ≤ D*M := by
    rw [mul_comm,← div_le_iff₀ hD]
    exact le_max_right _ _
  have hl := log_nonneg hM
  refine ⟨C * D * (1 + log M), by positivity, ?_⟩
  intro S θ u hs hb r hr
  refine h (hs.2.2.2.2.2 r hr).2.1 (hs.rapid_at hr) D M hD hM
    ((hs.bound_iff hr hD.le).mpr ?_) ?_ (fun z => (hb r hr z).trans hh)
  · exact fun z => ((hf.1 z).trans (mul_le_of_le_one_right hA.le (weight_le_one z))).trans hd
  · rw [hs.mass_of_symbol (SymbolBound.doublePower_bound le_rfl) hr]
    exact le_max_right _ _

theorem euler_theory : Local (doublePower 0) ∧ Continues (doublePower 0) := by
  obtain ⟨K,M,hM,hk,hr⟩ := euler_kernel
  exact ⟨local_of_kernel hk hM hr,continue_of_slabLip hk hM hr euler_slabLip⟩

theorem euler_level :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
      Closed (doublePower 0) f T θ u → ∀ {A : ℝ}, 0 < A → (∀ z, |f z| ≤ A) →
      (∫ z, |f z|) ≤ A → ∀ t ∈ Icc 0 T, level A (θ t) ≤ level A f * exp (C*A*t) := by
  obtain ⟨C,hC,he⟩ := euler_lip euler_law
  refine ⟨C,hC,?_⟩
  intro f T θ u h A hA hf hi t ht
  have hu (r : ℝ) (hr : r ∈ Icc 0 T) (x y : Point) :
      ‖u r x - u r y‖ ≤ C*A*id (level A (θ r))*‖x-y‖ := by
    have hm := h.mass_of_symbol (SymbolBound.doublePower_bound le_rfl) hr
    have hg := h.rapid_at hr
    apply he (h.2.2.2.2.2 r hr).2.1 hg A _ hA
      (le_max_left (1:ℝ) (slope (θ r) / A)) ((h.bound_iff hr hA.le).mpr hf) (hm.trans_le hi)
    intro z
    refine (hg.le_slope z).trans ?_
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp (le_max_right _ _)
  have hd (x : ℝ) (hx : 1 ≤ x) : HasDerivAt log (1/id x) x :=
    (hasDerivAt_id' x).log (zero_lt_one.trans_le hx).ne'
  have hh := h.level_clock (P := id) hA hC hu continuousOn_id
    (fun _ h' => zero_lt_one.trans_le h') (monotone_id.monotoneOn _) zero_lt_one hd ht
  rw [one_mul] at hh
  simpa only [exp_add, exp_log (level_pos _ _)] using exp_le_exp.mpr hh

theorem global_euler : Regular (doublePower 0) := by
  by_contra hn
  obtain ⟨hl,hc⟩ := euler_theory
  obtain ⟨f,hf,T,hT,θ,u,hs,_,hb⟩ := (hc.alternative hl).mp hn
  obtain ⟨A,hA,hf'⟩ := bound_exists hf
  have ha := zero_lt_one.trans_le hA
  let D := max A (∫ z, |f z|)
  have hd : A ≤ D := le_max_left _ _
  have hD := ha.trans_le hd
  have h₀ : ∀ z, |f z| ≤ D := fun z =>
    ((hf'.1 z).trans (mul_le_of_le_one_right ha.le (weight_le_one z))).trans hd
  obtain ⟨C,hC,he⟩ := euler_level
  obtain ⟨t,ht,x,hx⟩ := hb (D * exp (level D f * exp (C*D*T)-1))
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have h := hs S ⟨ht.1.trans_lt htS,hST⟩
  have ht' : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
  have hh := (he h hD h₀ (le_max_right _ _) t ht').trans <|
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le
      (mul_nonneg hC.le hD.le))) (level_pos D f).le
  exact hx.not_ge (((h.rapid_at ht').le_slope x).trans ((level_slope hD _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_right hh _)) hD.le)))

theorem doublePower_regular {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Local (doublePower p) ∧ Regular (doublePower p) := by
  rcases hp.eq_or_lt with rfl | h
  · exact ⟨euler_theory.1,global_euler⟩
  exact ⟨(doublePower_local h hp1).1,global_doublePower h hp1⟩

end LogEuler.Plane
