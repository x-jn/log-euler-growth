/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Physical
public import LogEuler.All.KernelSign
public import LogEuler.All.Slow

/-! Asymptotic angular coefficient and an exact pairing at a zero at the origin. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace LogEuler.Plane

/-- Exact mixed strain factor with inverse squared separation q. The value at z = 0 is zero. -/
def angular (m d : ℝ → ℝ) (z : Point) : ℝ :=
  let q := ((4 : ℕ) : ℝ) / (z.1^2 + z.2^2)
  z.1*z.2 * q^2 / (((16 : ℕ) : ℝ)*π) * m (√q) * d q

/-- A bounded radial correction tending to one at high frequency, with an absolutely convergent spatial pairing. -/
def MixedEstimate (m : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → |d q| ≤ C) ∧
    ∀ {f : Field} {u : Point → Point}, Velocity m f u → Rapid f → f 0 = 0 →
      Integrable (fun z => f z * angular m d z) ∧
      -(fderiv ℝ u 0 (1,0)).1 = ∫ z, f z * angular m d z

namespace Higher

theorem Law.mixed {m P : ℝ → ℝ} {n : ℕ} {μ : Measure ℝ} [SFinite μ]
    (h : Law n m μ) (hm : SymbolBound m) (hs : Slowly m) (he : MomentEstimate m P) :
    MixedEstimate m := by
  refine ⟨rescaled m μ (radial n),h.radial_tendsto hs,h.radial_uniform hs,?_⟩
  have hk : crossKernel n μ = angular m (rescaled m μ (radial n)) := by
    funext z
    have hn : 0 ≤ scale z := by unfold scale sq; positivity
    rcases hn.eq_or_lt with h0 | hq
    · change crossKernel n μ z =
        z.1*z.2 * (scale z)^2 / (16*π) * m (√(scale z)) * rescaled m μ (radial n) (scale z)
      simp [crossKernel,crossHeat,← h0]
    exact (h.crossKernel_eq hs hq).2
  intro f u hv hf hz
  rw [← hk]
  exact h.cross_physical hm he hv hf hz

end Higher

theorem logPower_mixed {p : ℝ} (hp : 0 < p) : MixedEstimate (logPower p) := by
  obtain ⟨n,μ,_,h⟩ := Higher.log_law hp
  exact h.mixed (SymbolBound.logPower_bound hp.le) (Higher.log_slow hp) (Higher.log_moment hp)

theorem doublePower_mixed {p : ℝ} (hp : 0 < p) : MixedEstimate (doublePower p) := by
  obtain ⟨n,μ,_,h⟩ := Higher.double_law hp
  exact h.mixed (SymbolBound.doublePower_bound hp.le) (Higher.double_slow hp)
    (Higher.double_moment hp)

end LogEuler.Plane
