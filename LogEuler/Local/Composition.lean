/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Local.Core

/-! Uniform estimates for derivatives of a composition at a point. -/
@[expose] public section
noncomputable section
open scoped ContDiff
namespace LogEuler.Plane.Picard

/-- A dimension-independent majorant for the order-`k` chain rule. -/
def compConst (k : ℕ) (M : ℝ) : ℝ :=
  Fintype.card (OrderedFinpartition k) * M ^ (k + 1)

theorem compConst_ge_one (k : ℕ) {M : ℝ} (hM : 1 ≤ M) : 1 ≤ compConst k M := by
  have hcard : 1 ≤ Fintype.card (OrderedFinpartition k) := Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hcard) (one_le_pow₀ hM)

/-- With at least two nonempty blocks, none can have the full size. -/
private theorem block_lt {k : ℕ} (c : OrderedFinpartition k) (hc : 1 < c.length)
    (i : Fin c.length) : c.partSize i < k := by
  have he : ∑ j, c.partSize j = k := by simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
  have : Nontrivial (Fin c.length) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hc)
  obtain ⟨j, hj⟩ := exists_ne i
  exact (Finset.single_lt_sum (f := c.partSize) hj (Finset.mem_univ i)
    (Finset.mem_univ j) (c.partSize_pos _) (fun _ _ _ => Nat.zero_le _)).trans_eq he

private theorem block_product {k : ℕ} (c : OrderedFinpartition k) {U : ℝ}
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (h : ∀ i, b (c.partSize i) ≤ U) : ∏ i, b (c.partSize i) ≤ U ^ c.length := by
  refine (Finset.prod_le_prod₀ (g := fun _ => U) (fun _ _ => hb _)
    (fun i _ => h i)).trans_eq ?_
  simp

/-- Only one factor needs the larger bound `M * S`. In the one-block
case the outer derivative has order one. Otherwise every inner order
is strictly below `k`. -/
private theorem block_majorant {k : ℕ} (hk : 1 ≤ k) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S)
    {a b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (ha₁ : a 1 ≤ M) (ha : ∀ j, 1 ≤ j → j ≤ k → a j ≤ M * S)
    (hb₀ : ∀ j, 1 ≤ j → j < k → b j ≤ M)
    (hb₁ : ∀ j, 1 ≤ j → j ≤ k → b j ≤ M * S)
    (c : OrderedFinpartition k) :
    a c.length * ∏ i, b (c.partSize i) ≤ M ^ (k + 1) * S := by
  have hM₀ := zero_le_one.trans hM
  have hS₀ := zero_le_one.trans hS
  have hprod : 0 ≤ ∏ i, b (c.partSize i) := Finset.prod_nonneg fun _ _ => hb _
  have hc : 1 ≤ c.length := c.length_pos hk
  have hpow : M ^ c.length ≤ M ^ k := pow_le_pow_right₀ hM c.length_le
  rcases hc.eq_or_lt with h | h
  · have hp := block_product c hb (fun i => hb₁ _ (c.partSize_pos i) (c.partSize_le i))
    rw [show (M * S) ^ c.length = M * S by rw [← h, pow_one]] at hp
    have ha' : a c.length ≤ M := by rwa [← h]
    calc
      _ ≤ M * (M * S) := mul_le_mul ha' hp hprod hM₀
      _ = M ^ 2 * S := by ring
      _ ≤ M ^ (k + 1) * S :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega)) hS₀
  · have hp := block_product c hb (fun i => hb₀ _ (c.partSize_pos i) (block_lt c h i))
    calc
      _ ≤ M * S * M ^ k := mul_le_mul (ha _ hc c.length_le) (hp.trans hpow)
        hprod (mul_nonneg hM₀ hS₀)
      _ = M ^ (k + 1) * S := by rw [pow_succ]; ring

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {x : E}

private theorem comp_majorant {k : ℕ} (hk : 1 ≤ k) {M S : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (hf₁ : ‖iteratedFDeriv ℝ 1 f (g x)‖ ≤ M)
    (hf' : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ M * S)
    (hg₀ : ∀ j, 1 ≤ j → j < k → ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    (hg' : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j g x‖ ≤ M * S) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ compConst k M * S := by
  rw [iteratedFDeriv_comp hf hg (by simp : (k : ℕ∞ω) ≤ ∞),
    FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le_of_le _ (n := fun _ => M ^ (k + 1) * S) ?_).trans_eq ?_
  · intro c _
    exact (c.norm_compAlongOrderedFinpartition_le
      (iteratedFDeriv ℝ c.length f (g x)) (fun i => iteratedFDeriv ℝ (c.partSize i) g x)).trans
        (block_majorant (a := fun j => ‖iteratedFDeriv ℝ j f (g x)‖)
          (b := fun j => ‖iteratedFDeriv ℝ j g x‖) hk hM hS (fun j => norm_nonneg _)
          hf₁ hf' hg₀ hg' c)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, compConst, mul_assoc]

/-- The highest derivatives enter only linearly. All lower positive
orders are bounded independently of the function values. -/
theorem norm_comp_top {k : ℕ} (hk : 2 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (hf' : ∀ i, 1 ≤ i → i < k → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ M)
    (hg' : ∀ i, 1 ≤ i → i < k → ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤
      compConst k M * (1 + ‖iteratedFDeriv ℝ k f (g x)‖ + ‖iteratedFDeriv ℝ k g x‖) := by
  let S := 1 + ‖iteratedFDeriv ℝ k f (g x)‖ + ‖iteratedFDeriv ℝ k g x‖
  have hS : 1 ≤ S := le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _))
    (norm_nonneg _)
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hsmall := le_mul_of_one_le_right hM₀ hS
  have hlarge := le_mul_of_one_le_left hS₀ hM
  refine comp_majorant (by omega : 1 ≤ k) hM hS hf hg (hf' 1 le_rfl hk) ?_ hg' ?_
  · intro j hj hjk
    rcases hjk.eq_or_lt with rfl | hlt
    · exact (le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _)).trans hlarge
    · exact (hf' _ hj hlt).trans hsmall
  · intro j hj hjk
    rcases hjk.eq_or_lt with rfl | hlt
    · exact (le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _))).trans hlarge
    · exact (hg' _ hj hlt).trans hsmall

/-- If both factors are bounded through the requested order, composition
has a bound involving only that order and the common bound. -/
theorem norm_comp_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (hf' : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ M)
    (hg' : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ compConst k M := by
  simpa only [mul_one] using comp_majorant hk hM le_rfl hf hg (hf' 1 le_rfl hk)
    (by simpa only [mul_one] using hf') (fun i hi hi' => hg' i hi hi'.le)
    (by simpa only [mul_one] using hg')

/-- The constant is chosen before the functions and the evaluation point. -/
theorem exists_comp_top {k : ℕ} (hk : 2 ≤ k) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : F → G} {g : E → F} {x : E},
      ContDiffAt ℝ ∞ f (g x) → ContDiffAt ℝ ∞ g x →
      (∀ i, 1 ≤ i → i < k → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ M) →
      (∀ i, 1 ≤ i → i < k → ‖iteratedFDeriv ℝ i g x‖ ≤ M) →
      ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤
        C * (1 + ‖iteratedFDeriv ℝ k f (g x)‖ + ‖iteratedFDeriv ℝ k g x‖) :=
  ⟨compConst k M, compConst_ge_one k hM, fun hf hg hf' hg' => norm_comp_top hk hM hf hg hf' hg'⟩

/-- A single constant controls all positive orders through `k` simultaneously.
For `k=0` the assertion does not impose a bound on values. -/
theorem exists_comp_through (k : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : F → G} {g : E → F} {x : E},
      ContDiffAt ℝ ∞ f (g x) → ContDiffAt ℝ ∞ g x →
      (∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ M) →
      (∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i g x‖ ≤ M) →
      ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ C := by
  let C := ∑ i ∈ Finset.range (k + 1), compConst i M
  have hC {i : ℕ} (hi : i ≤ k) : compConst i M ≤ C :=
    Finset.single_le_sum (f := fun j => compConst j M)
      (fun j _ => zero_le_one.trans (compConst_ge_one j hM)) (Finset.mem_range_succ_iff.mpr hi)
  refine ⟨C, (compConst_ge_one k hM).trans (hC le_rfl), ?_⟩
  intro f g x hf hg hf' hg' i hi hik
  exact (norm_comp_le hi hM hf hg (fun j hj hji => hf' j hj (hji.trans hik))
    (fun j hj hji => hg' j hj (hji.trans hik))).trans (hC hik)

end LogEuler.Plane.Picard
