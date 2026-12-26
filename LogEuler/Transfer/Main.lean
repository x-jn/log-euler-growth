/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transfer.Target
public import LogEuler.Transfer.Data
public import LogEuler.Transfer.Scale
public import LogEuler.Transfer.Constants
public import LogEuler.Transfer.Open
public import LogEuler.Transfer.Readout

/-! A whole smooth slab of simultaneous activation inside an initially empty strip. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Transfer

theorem filling : Filling single := by
  obtain ⟨C,hC,hdata⟩ := data
  obtain ⟨P,K,hP,hK,ha,hp,hk⟩ := choose C hC
  let D := 4 * (K*P)
  let J := D - 4*P
  have hK' : 6*P ≤ K*P := Nat.mul_le_mul_right _ hK
  have hD : D = 4*(K*P) := rfl
  have hJ : J + 4*P = D := Nat.sub_add_cancel (by omega)
  have hJ' : 1 ≤ J := by omega
  have hc := growthL_pos (m := K*P) (by omega)
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨J,D,hJ',by omega,C,P * log 2 / growthL (K*P),hC,by positivity,?_⟩
  intro r hr
  let n := P*r
  let m := K*n
  let k := J*r
  have hn' : r ≤ n := Nat.le_mul_of_pos_left _ hP
  have hn : 1 ≤ n := hr.trans_le hn'
  have hm : 6*n ≤ m := Nat.mul_le_mul_right n hK
  have hm' : 1 ≤ m := by omega
  have hd : D*r = 4*m := by dsimp [m,n,D]; ring
  have hrel : k+4*n = 4*m := by
    rw [← hd,← hJ,add_mul,mul_assoc 4 P]
  have hgap : 56 * strainConst * (↑(6*n:ℕ):ℝ) ≤ gain * m := by
    unfold m
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨f,he,hf⟩ := hdata (4*m) ((1/2:ℝ)^k) (by positivity)
  have hlarge : slope f ≤ (2:ℝ)^(4*m+n) := by
    rw [pow_add,mul_comm]
    exact hf.trans (mul_le_mul_of_nonneg_right
      (ha.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right P hr))) (by positivity))
  obtain ⟨θ,u,h,hs,hu⟩ := dyadic_control hn (by omega : n ≤ m) he.1 he.2.2.2.2.2.1 hlarge
  obtain ⟨hsmall,hmax,hR⟩ := radii hn hm hrel
  have hc' := uniform_rate hn hm hrel hgap he h hs hu
  refine ⟨f,θ,u,growthTime m n,duration hP hK hr,?_⟩
  rw [hd]
  refine ⟨he,inv_slope (edge_slope he (by positivity) (by positivity)
    (hsmall.trans (pow_le_one₀ (by norm_num) (by norm_num)))),hf,h,?_⟩
  intro t htime
  have ht' : t ∈ Icc 0 (growthTime m n) := ⟨(half_pos h.1).le.trans htime.1,htime.2⟩
  have hentry (j : ℕ) (hj : j < r) : Active (θ t) (k+j) ((1/2:ℝ)^(4*m+r)) := by
    obtain ⟨hl,hr',hv,hq⟩ := reach hr hn' hrel hj (late hr hm' hp htime.1)
    exact activate h he (by positivity) ht' (growthL_pos hm').le hu
      (growth_exp hm' n).le hR hmax hc' hl hr' hv hq
  have ho := (h.symmetry unique_single he.2.2.2.1 he.2.2.2.2.1 ht').2.1
  have hg := h.rapid_at ht'
  exact ⟨hentry,inv_slope (gap_slope hg (hentry 0 hr)),
    pressure_readout hg ho (h.2.2.2.2.2 t ht').2.1 (by omega : r ≤ k) hentry⟩

end LogEuler.Plane.Transfer
