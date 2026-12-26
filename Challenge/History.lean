/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Challenge.Base

/-! Specifications for the single logarithm and the independent challenges. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler
namespace Plane

namespace Feed

/-- A logarithmic weight on the open first quadrant. -/
def depth (x : Point) : ℝ :=
  1 + (2 * log (1 + x.1) - log x.1) + (2 * log (1 + x.2) - log x.2)

/-- Increment control in the two cones where the chosen coordinate is comparable to the larger one. -/
def Tangent (g : Field) (K : ℝ) : Prop :=
  (∀ x y h : ℝ, |y| ≤ 2 * |x| → |x| * |g (x+h,y) - g (x,y)| ≤ K * |h|) ∧
  (∀ x y h : ℝ, |x| ≤ 2 * |y| → |y| * |g (x,y+h) - g (x,y)| ≤ K * |h|)

/-- Coordinate increments relative to the distance to the corresponding axis. -/
def Relative (g : Field) (K : ℝ) : Prop :=
  (∀ x y h : ℝ, |x| * |g (x+h,y) - g (x,y)| ≤ K * |h|) ∧
  (∀ x y h : ℝ, |y| * |g (x,y+h) - g (x,y)| ≤ K * |h|)

/-- Positive power decay towards both reflection axes. -/
def Depleted (g : Field) (B b : ℝ) : Prop :=
  ∀ x : Point, 0 < x.1 → 0 < x.2 → |g x| ≤ B * exp (-b * depth x)

/-- An integrable upper bound on an open lifespan. -/
def Budget (T : ℝ) (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Ico 0 T) ∧ (∀ t ∈ Ico 0 T, 1 ≤ G t) ∧
  ∃ D : ℝ, ∀ S ∈ Ioo 0 T, (∫ t in (0:ℝ)..S, G t) ≤ D

/-- Depletion under the integrated tangential hypothesis. -/
def NoFeed (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    0 < T → OddOdd f → (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ G, Budget T G → (∀ t ∈ Ico 0 T, Tangent (θ t) (exp (G t))) →
    ∃ B b : ℝ, 1 ≤ B ∧ 0 < b ∧ ∀ t ∈ Ico 0 T, Depleted (θ t) B b

/-- Continuation under integrated relative increment control. -/
def Continue (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point},
    0 < T → OddOdd f → (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ G, Budget T G → (∀ t ∈ Ico 0 T, Relative (θ t) (exp (G t))) →
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r

/-- Quantitative lower cost of attaining a large gradient. -/
def Expense (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → OddOdd f → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
    ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
    (∀ s ∈ Icc 0 T, Relative (θ s) (exp (G s))) →
      level 1 (θ T) ≤ C * exp (C * (∫ s in (0:ℝ)..T, G s))

end Feed

/-- Material labels on a closed time interval. -/
def Characteristic (u : ℝ → Point → Point) (T : ℝ) (X : ℝ → Point) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt X (u t (X t)) t

/-- Mixed derivative of the whole-space heat kernel. -/
def mixedHeat (h : ℝ) (z : Point) : ℝ :=
  (z.1 * z.2) / (16 * π * h ^ 3) * exp (-(sq z) / (4 * h))

/-- A single contribution at the origin. -/
def physicalSlice (f : Field) (h : ℝ) : ℝ := ∫ z, f z * mixedHeat h z

/-- The exact resolvent mixture integrand. -/
def mixtureValue (f : Field) (p : Point) : ℝ := exp (-p.2) * physicalSlice f (p.1*p.2)

namespace Feed

/-- Tangential differences tested only near an exponentially unbalanced particle. -/
def Probe (g : Field) (x : Point) (K : ℝ) : Prop :=
  (x.2 * K < x.1 → ∀ b ∈ Icc (0:ℝ) x.2, ∀ z : Point, ‖z‖ ≤ x.1 →
    x.1 * |g ((x.1,b) + z) - g (x.1,b+z.2)| ≤ K * ‖z‖) ∧
  (x.1 * K < x.2 → ∀ a ∈ Icc (0:ℝ) x.1, ∀ z : Point, ‖z‖ ≤ x.2 →
    x.2 * |g ((a,x.2) + z) - g (a+z.1,x.2)| ≤ K * ‖z‖)

/-- One fixed characteristic and all its local budgets. -/
def Travel (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → OddOdd f → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {T : ℝ} {θ : History} {u : ℝ → Point → Point}, Closed m f T θ u →
    ∀ x : Point, 0 < x.1 → 0 < x.2 → θ T x ≠ 0 →
      ∃ X : ℝ → Point, Characteristic u T X ∧ X T = x ∧
        (∀ s ∈ Icc 0 T, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ T x) ∧
        ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 T) → (∀ s ∈ Icc 0 T, 1 ≤ G s) →
          (∀ s ∈ Icc 0 T, Probe (θ s) (X s) (exp (G s))) →
          |θ T x| ≤ C * exp (-(exp (-C * (∫ s in (0:ℝ)..T, G s))) * depth x)

/-- A time-weighted depth functional. -/
def budgetValue (n : ℕ) (c T s H : ℝ) : ℝ :=
  (T - s) * H ^ (n+2) + c * H ^ (n+1)

/-- Local tangential contrast forced by any net increase. -/
def Crossing (m : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {t : ℝ} {θ : History} {u : ℝ → Point → Point},
    Closed m f t θ u → OddOdd f → (∀ z, |f z| ≤ A) →
    ∀ {X : ℝ → Point}, Characteristic u t X →
    (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2) →
    ∀ {a T : ℝ}, 0 ≤ a → a < t → t ≤ T → T-a ≤ c →
    budgetValue n c T a (depth (X a)) < budgetValue n c T t (depth (X t)) →
    ∃ s ∈ Ioo a t, ¬Probe (θ s) (X s) (exp (c / (T-s)))

/-- Truncation according to radius and transported amplitude. -/
def quiet (f : Field) (B D : ℝ) : Field :=
  fun z => if -log ‖z‖ ≤ D * (1 + log (B / |f z|)) ^ 2 then f z else 0

/-- Absolute pressure and its integrability. -/
def BoundedCharge (g : Field) (C : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → Integrable (fun z => |g z| * |mixedHeat h z|)) ∧
  let F := fun p : Point => exp (-p.2) * (∫ z, |g z| * |mixedHeat (p.1*p.2) z|)
  IntegrableOn F mixDomain ∧ (∫ p in mixDomain, F p) ≤ C

/-- The complementary contribution. -/
def deep (g : Field) (B : ℝ) : Field := g - quiet g B 1

/-- Recovery of the signed physical compression to bounded error. -/
def Represents (g : Field) (v : Point → Point) (B C : ℝ) : Prop :=
  BoundedCharge (quiet g B 1) C ∧
  (∀ h : ℝ, 0 < h → Integrable (fun z => deep g B z * mixedHeat h z)) ∧
  IntegrableOn (mixtureValue (deep g B)) mixDomain ∧
    |-(fderiv ℝ v 0 (1,0)).1 - (∫ p in mixDomain, mixtureValue (deep g B) p)| ≤ C

/-- First crossings along a particular label, with pointwise derivative information. -/
def PassageTest (T a t c B : ℝ) (θ : History) (X : ℝ → Point) : Prop :=
  ∀ r : ℝ, c * (1 + log (B / |θ t (X t)|)) ^ 2 < r →
    r < c * (-log ‖X t‖) →
    ∃ s ∈ Ioo a t, budgetValue 0 c T s (depth (X s)) = r ∧
      (∀ q ∈ Ico a s, budgetValue 0 c T q (depth (X q)) < r) ∧
      ((2:ℕ):ℝ) * c ≤ (T-s) * depth (X s) ∧
      (∃ d : ℝ, Tendsto
        (fun q => (depth (X q) - depth (X s)) / (q-s)) (𝓝[≠] s) (𝓝 d) ∧
        ((2:ℕ):ℝ) * depth (X s) ≤ ((5:ℕ):ℝ) * ((T-s) * d)) ∧
      ¬Probe (θ s) (X s) (exp (c / (T - s)))

/-- A uniform pressure decomposition and a supply requirement valid at every sufficiently late observation. -/
def Renewal : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧
    ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    OddOdd f → (∀ z, |f z| ≤ A) → (∀ S ∈ Ioo 0 T, Closed single f S θ u) →
    ∀ t₀ ∈ Ico 0 T, ∃ a ∈ Ioo t₀ T, ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧
    ∀ t ∈ Ioo a T, Represents (θ t) (u t) B C ∧
      ∀ x : Point, 0 < x.1 → 0 < x.2 → deep (θ t) B x ≠ 0 →
        (1 + log (B / |θ t x|)) ^ 2 < -log ‖x‖ ∧
        ∃ X, Characteristic u t X ∧ X t = x ∧
          (∀ s ∈ Icc 0 t, 0 < (X s).1 ∧ 0 < (X s).2 ∧ θ s (X s) = θ t x) ∧
          PassageTest T a t c B θ X

end Feed

end Plane
end LogEuler
