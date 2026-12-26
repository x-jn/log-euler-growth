/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Saddle.Core
import LogEuler.Axis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Small material triangles. The trace of the spatial differential cancels
the two linear terms in the rate of change of the oriented area. A uniform
spatial modulus then controls the two remaining chord errors. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Saddle

variable {m P : ℝ → ℝ} {f : Field} {u : Wind} {θ : History}
  {T t s : ℝ} {Φ : Flow} {X Y Z : ℝ → Point}

private theorem chord_modulus (h : Closed m f T θ u) (hm : SymbolBound m)
    (he : LipEstimate m P) (hp : ∀ l : ℝ, 1 ≤ l → 0 ≤ P l)
    (hw : Tendsto (fun R : ℝ => R * P (1+log (2/R))) (𝓝[>] 0) (𝓝 0))
    {q : ℝ} (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Icc 0 T, ∀ x y : Point, ‖y-x‖ ≤ R →
      ‖u r y - u r x - fderiv ℝ (u r) x (y-x)‖ ≤ q * ‖y-x‖ := by
  obtain ⟨C,_,hc⟩ := he.gradient_window hm hp
  obtain ⟨B,hB⟩ := h.2.2.2.2.1 0 1
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have ht : Tendsto (fun R : ℝ => C * (M*R) * P (1+log (2/R))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using hw.const_mul (C*M)
  have hs : ∀ᶠ R : ℝ in 𝓝[>] 0, R ∈ Ioc (0:ℝ) 2 := Ioc_mem_nhdsGT zero_lt_two
  obtain ⟨R,hR,hr⟩ := (hs.and (ht.eventually (ge_mem_nhds hq))).exists
  refine ⟨R,hR.1,fun r hr' x y hy => ?_⟩
  have hv := (h.2.2.2.2.2 r hr').2.1
  have hf := h.rapid_at hr'
  have hb (z : Point) : ‖fderiv ℝ (θ r) z‖ ≤ M := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using
      (hB r hr' z).trans (le_max_right 1 B)
  have hd (z : Point) (hz : z ∈ Metric.closedBall x R) :
      ‖fderiv ℝ (u r) z - fderiv ℝ (u r) x‖ ≤ q :=
    (hc M R hM hR.1 hR.2 hv hf hb z x (by simpa only [Metric.mem_closedBall,
      dist_eq_norm] using hz)).trans hr
  exact (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (hv.smooth_of_bound hm hf.moments).differentiable (by simp) z) hd
    (Metric.mem_closedBall_self hR.1.le) (by simpa only [Metric.mem_closedBall, dist_eq_norm])

private theorem wedge_bound (v w : Point) : |wedge v w| ≤ 2 * (‖v‖ * ‖w‖) := by
  rw [wedge, two_mul]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, ← Real.norm_eq_abs]
  exact add_le_add (mul_le_mul (norm_fst_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _))

private theorem trace_cancel (A : Point →L[ℝ] Point)
    (ha : (A (1,0)).1 + (A (0,1)).2 = 0) (v w : Point) :
    wedge (A v) w + wedge v (A w) = 0 := by
  have hcoord (z : Point) : A z = z.1 • A (1,0) + z.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  calc
    _ = ((A (1,0)).1 + (A (0,1)).2) * wedge v w := by
      rw [hcoord v, hcoord w]
      simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ = _ := by rw [ha, zero_mul]

private theorem area_rate_bound (A : Point →L[ℝ] Point)
    (ha : (A (1,0)).1 + (A (0,1)).2 = 0)
    {q D : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D) {v w a b : Point}
    (hv : ‖v‖ ≤ D) (hw : ‖w‖ ≤ D)
    (hu : ‖a - A v‖ ≤ q * ‖v‖) (hz : ‖b - A w‖ ≤ q * ‖w‖) :
    |wedge a w + wedge v b| ≤ 4*q*D^2 := by
  have he : wedge a w + wedge v b = wedge (a - A v) w + wedge v (b - A w) := by
    conv_lhs => rw [← sub_zero (wedge a w + wedge v b), ← trace_cancel A ha v w]
    simp only [wedge, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (wedge_bound _ _) (wedge_bound _ _)).trans ?_)
  have hv' := hu.trans (mul_le_mul_of_nonneg_left hv hq)
  have hw' := hz.trans (mul_le_mul_of_nonneg_left hw hq)
  calc
    _ ≤ 2 * (q*D*D) + 2 * (D*(q*D)) := by gcongr
    _ = _ := by ring

private def panel (X Y Z : ℝ → Point) (r : ℝ) : ℝ :=
  wedge (Y r - X r) (Z r - X r)

private def panelRate (u : Wind) (X Y Z : ℝ → Point) (r : ℝ) : ℝ :=
  wedge (u r (Y r) - u r (X r)) (Z r - X r) +
  wedge (Y r - X r) (u r (Z r) - u r (X r))

private theorem panel_motion (hx : Characteristic u T X) (hy : Characteristic u T Y)
    (hz : Characteristic u T Z) :
    ContinuousOn (panel X Y Z) (Icc 0 T) ∧
    ∀ r ∈ Ioo 0 T, HasDerivAt (panel X Y Z) (panelRate u X Y Z r) r := by
  have h₁ := hy.1.sub hx.1
  have h₂ := hz.1.sub hx.1
  refine ⟨(h₁.fst.mul h₂.snd).sub (h₁.snd.mul h₂.fst), ?_⟩
  intro r hr
  have hA := (hy.first_derivative r hr).sub (hx.first_derivative r hr)
  have hB := (hy.second_derivative r hr).sub (hx.second_derivative r hr)
  have hC := (hz.first_derivative r hr).sub (hx.first_derivative r hr)
  have hD := (hz.second_derivative r hr).sub (hx.second_derivative r hr)
  convert (hA.mul hD).sub (hB.mul hC) using 1
  · rfl
  simp only [panelRate, wedge, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

/-- The derivative is used only on the open time interval. Both endpoints
may be observation times in either order. -/
private theorem time_error {F D : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ContinuousOn F (Icc 0 T)) (hd : ∀ r ∈ Ioo 0 T, HasDerivAt F (D r) r)
    (hb : ∀ r ∈ Ioo 0 T, |D r| ≤ C) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    |F s - F t| ≤ C*T := by
  have ordered {a b : ℝ} (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) (hab : a ≤ b) :
      |F b - F a| ≤ C*T := by
    rcases hab.eq_or_lt with rfl | hlt
    · rw [sub_self, abs_zero]
      exact mul_nonneg hC (ht.1.trans ht.2)
    have hi : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha.1 hb'.2
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F D hlt
      (hc.mono (Icc_subset_Icc ha.1 hb'.2)) (fun r hr => hd r (hi hr))
    rw [← (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he, abs_mul,
      abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul (hb r (hi hr)) ((sub_le_self _ ha.1).trans hb'.2) (sub_nonneg.mpr hlt.le) hC
  rcases le_total t s with h | h
  · exact ordered ht hs h
  rw [abs_sub_comm]
  exact ordered hs ht h

/-- The relative oriented area tends to one uniformly in the initial vertex
and in both time arguments over the entire slab. -/
theorem small_triangle_uniform (h : Closed m f T θ u) (hm : SymbolBound m)
    (he : LipEstimate m P) (hp : ∀ l : ℝ, 1 ≤ l → 0 ≤ P l)
    (hw : Tendsto (fun R : ℝ => R * P (1+log (2/R))) (𝓝[>] 0) (𝓝 0))
    (hf : Tracks u T Φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x : Point,
      |Tri Φ t x b s / b^2 - 1| < ε := by
  obtain ⟨L,hL,hl⟩ := hf.2.2
  have hpL := zero_lt_one.trans_le hL
  have hpT := h.1
  let q := ε / (8 * L^2 * T)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨R,hR,hr⟩ := chord_modulus h hm he hp hw hq
  filter_upwards [Ioc_mem_nhdsGT (div_pos hR hpL)] with b hb t ht s hs x
  have hpos : 0 < b := hb.1
  have hbr : L*b ≤ R := by rw [mul_comm]; exact (le_div_iff₀ hpL).mp hb.2
  let X := Φ t x
  let Y := Φ t (x+(b,0))
  let Z := Φ t (x+(0,b))
  have hy (r : ℝ) (hr : r ∈ Icc 0 T) : ‖Y r - X r‖ ≤ L*b := by
    refine (hl t ht r hr (x+(b,0)) x).trans_eq ?_
    rw [add_sub_cancel_left, Prod.norm_def]
    simp [abs_of_pos hpos, hpos.le]
  have hz (r : ℝ) (hr : r ∈ Icc 0 T) : ‖Z r - X r‖ ≤ L*b := by
    refine (hl t ht r hr (x+(0,b)) x).trans_eq ?_
    rw [add_sub_cancel_left, Prod.norm_def]
    simp [abs_of_pos hpos, hpos.le]
  obtain ⟨hX,hXt⟩ := hf.1 t ht x
  obtain ⟨hY,hYt⟩ := hf.1 t ht (x+(b,0))
  obtain ⟨hZ,hZt⟩ := hf.1 t ht (x+(0,b))
  have hstart : panel X Y Z t = b^2 := by
    simp [panel, X, Y, Z, hXt, hYt, hZt, wedge, pow_two]
  have hbnd (r : ℝ) (hr' : r ∈ Ioo 0 T) : |panelRate u X Y Z r| ≤ 4*q*(L*b)^2 := by
    have hi := Ioo_subset_Icc_self hr'
    have hd := (h.2.2.2.2.2 r hi).2.1.divergence_of_bound hm (h.rapid_at hi).moments (X r)
    exact area_rate_bound _ hd hq.le (by positivity) (hy r hi) (hz r hi)
      (hr r hi (X r) (Y r) ((hy r hi).trans hbr))
      (hr r hi (X r) (Z r) ((hz r hi).trans hbr))
  obtain ⟨hc,hd⟩ := panel_motion hX hY hZ
  have herr : |panel X Y Z s - panel X Y Z t| ≤ 4*q*(L*b)^2*T :=
    time_error (by positivity) hc hd hbnd ht hs
  rw [hstart] at herr
  change |panel X Y Z s / b^2 - 1| < ε
  rw [div_sub_one (by positivity : b^2 ≠ 0), abs_div, abs_of_pos (by positivity : 0 < b^2)]
  calc
    _ ≤ 4*q*(L*b)^2*T / b^2 := div_le_div_of_nonneg_right herr (sq_nonneg _)
    _ = ε/2 := by unfold q; field_simp; norm_num
    _ < ε := half_lt_self hε

theorem small_triangle (h : Closed m f T θ u) (hm : SymbolBound m)
    (he : LipEstimate m P) (hp : ∀ l : ℝ, 1 ≤ l → 0 ≤ P l)
    (hw : Tendsto (fun R : ℝ => R * P (1+log (2/R))) (𝓝[>] 0) (𝓝 0))
    (hf : Tracks u T Φ) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (x : Point) :
    Tendsto (fun b : ℝ => Tri Φ t x b s / b^2) (𝓝[>] 0) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [small_triangle_uniform h hm he hp hw hf hε] with b hb
  rw [Real.dist_eq]
  exact hb t ht s hs x

end LogEuler.Plane.Saddle
