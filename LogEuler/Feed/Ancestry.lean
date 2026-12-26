/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Feed.Parent
public import LogEuler.Feed.Actual

/-! All generations on a single arbitrarily late tail. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Feed


theorem ancestry : Ancestry := by
  intro A hA
  let c := coefficient A 1
  have hc : 0 < c := coefficient_pos hA 1
  refine ⟨c,hc,?_⟩
  intro f T θ u _ ho hf hs t₀ ht₀ n
  let d := c / (8 * ((n:ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  have hdc : d ≤ c := div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨a,hl,haT⟩ := exists_between (max_lt ht₀.2 (sub_lt_self T hd))
  have ⟨hi,he⟩ := max_lt_iff.mp hl
  have ha := ht₀.1.trans_lt hi
  have hca : T-a ≤ c := by linarith only [he,hdc]
  have hg (s : ℝ) (h : s ∈ Ioo a T) :
      (n:ℝ) + 1 ≤ c / (8 * (T-s)) := by
    have hr := sub_pos.mpr h.2
    rw [le_div_iff₀ (by positivity)]
    have hh : T-s ≤ c / (8 * ((n:ℝ)+1)) := by change T-s ≤ d; linarith only [he,h.1]
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  refine ⟨a,⟨hi,haT⟩,?_,?_⟩
  · simpa using hg
  have htail (s : ℝ) (h : s ∈ Ioo a T) : 1 ≤ c / (8 * (T-s)) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (hg s h)
  have sa := hs a ⟨ha,haT⟩
  have hat : a ∈ Icc 0 a := ⟨ha.le,le_rfl⟩
  obtain ⟨D,_,hD⟩ := initial_one (sa.rapid_at hat) (sa.parity unique_single ho hat).1
  let I := Ici (max A D)
  have hAB (b : I) : A ≤ b.val := (le_max_left _ D).trans b.property
  have next (b : I) : ∃ q : I, b.val + 1 ≤ q.val ∧ Link θ u T a A c b.val q.val := by
    have hdb : D ≤ b.val := (le_max_right A _).trans b.property
    have hbd : Depleted (θ a) b.val 1 := fun x hx hy =>
      (hD x hx hy).trans (mul_le_mul_of_nonneg_right hdb (exp_pos _).le)
    obtain ⟨q,hq,hlink⟩ := build_link hA (hAB b) ho hf hs ha hca htail hbd
    exact ⟨⟨q,le_trans b.property (by linarith only [hq] : b.val ≤ q)⟩,hq,hlink⟩
  choose step he using next
  let B : ℕ → I := Nat.rec ⟨max A D,le_rfl⟩ (fun _ b => step b)
  refine ⟨fun j => (B j).val,fun j =>
    ⟨hAB _,(he (B j)).1,?_,(he (B j)).2⟩⟩
  obtain ⟨C,hC,hq⟩ := quiet_bound _ (hA.trans (hAB (B j)))
  refine ⟨C,hC,?_⟩
  intro t ht
  have sol := hs t ⟨ha.trans ht.1,ht.2⟩
  have htt : t ∈ Icc 0 t := ⟨sol.1.le,le_rfl⟩
  have hb := (sol.bound_iff htt (zero_le_one.trans hA)).mpr hf
  obtain ⟨hm,hq'⟩ := hq (sol.rapid_at htt) (sol.parity unique_single ho htt).1
    (fun z => (hb z).trans (hAB _))
  have hrep := represents (sol.rapid_at htt) (sol.2.2.2.2.2 t htt).2.1 hm hq'
  have hinc (x : Point) (hx : 0 < x.1) (hy : 0 < x.2)
      (hdeep : deep (θ t) (B j).val x ≠ 0) : Incoming (θ t) (B j).val x := by
    obtain ⟨hz,hr⟩ := selected hdeep
    exact ⟨hx,hy,hz,hr.trans_le (neg_le_neg (log_le_log (lt_min hx hy) (short_le hx)))⟩
  refine ⟨hrep,?_,hinc⟩
  intro hh
  obtain ⟨x,hx,hy,hd⟩ := high_origin (sol.parity unique_single ho htt).1 hrep hh
  exact ⟨x,hinc x hx hy hd⟩

end LogEuler.Plane.Feed
