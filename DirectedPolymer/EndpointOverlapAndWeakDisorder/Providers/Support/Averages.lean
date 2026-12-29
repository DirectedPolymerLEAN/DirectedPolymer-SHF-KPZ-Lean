module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


/-- Positivity of the lower limit can be tested by an eventual positive lower bound. -/
theorem pos_liminf_averages_iff (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    0 < liminf (fun N : ℕ => (∑ i ∈ Finset.range N, u i) / (N : ℝ)) atTop ↔
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, b * (N : ℝ) ≤ ∑ i ∈ Finset.range N, u i := by
  let v (N : ℕ) := (∑ i ∈ Finset.range N, u i) / (N : ℝ)
  have lo : ∀ᶠ N in atTop, 0 ≤ v N := Eventually.of_forall fun N =>
    div_nonneg (Finset.sum_nonneg fun i _ => (hu i).1) (Nat.cast_nonneg _)
  have hi : ∀ᶠ N in atTop, v N ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).2 ?_
    simpa using (Finset.sum_le_sum (s := Finset.range N) (fun i _ => (hu i).2))
  change 0 < liminf v atTop ↔ _
  constructor
  · intro h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    refine ⟨b,hb,?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hb' (isBoundedUnder_of_eventually_ge lo),
      eventually_gt_atTop 0] with N hv hN
    exact (le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mp hv.le
  · rintro ⟨b,hb,H⟩
    apply hb.trans_le
    apply le_liminf_of_le (isBoundedUnder_of_eventually_le hi).isCoboundedUnder_ge
    filter_upwards [H,eventually_gt_atTop 0] with N hN hn
    exact (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < N)).mpr hN

/-- A shift by one position has an error bounded by a single term. -/
theorem pos_liminf_endpoints_iff (I R : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (hi : ∀ n, 0 ≤ I n ∧ I n ≤ 1) (hr : ∀ n, 0 ≤ R n ∧ R n ≤ 1)
    (h : ∀ n, q * R n ≤ I (n+1) ∧ I (n+1) ≤ R n) :
    (0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, I n) / (N : ℝ)) atTop ↔
     0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, R n) / (N : ℝ)) atTop) := by
  rw [pos_liminf_averages_iff I hi, pos_liminf_averages_iff R hr]
  have shift (N : ℕ) : (∑ n ∈ Finset.range N, I n) + I N =
      (∑ n ∈ Finset.range N, I (n+1)) + I 0 :=
    (Finset.sum_range_succ I N).symm.trans (Finset.sum_range_succ' I N)
  have large (b : ℝ) (hb : 0 < b) : ∀ᶠ N : ℕ in atTop, 1 ≤ b * (N : ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/b))] with N hN
    exact (div_le_iff₀' hb).mp hN
  constructor
  · rintro ⟨b,hb,H⟩
    refine ⟨b/2,half_pos hb,?_⟩
    filter_upwards [H,large _ (half_pos hb)] with N hN hlarge
    have ht := Finset.sum_le_sum (s := Finset.range N) (fun i _ => (h i).2)
    linarith only [ht,shift N,hN,hlarge,(hi N).1,(hi 0).2]
  · rintro ⟨b,hb,H⟩
    have hpos := half_pos (mul_pos hq hb)
    refine ⟨q*b/2,hpos,?_⟩
    filter_upwards [H,large _ hpos] with N hN hlarge
    have ht := Finset.sum_le_sum (s := Finset.range N) (fun i _ => (h i).1)
    rw [← Finset.mul_sum] at ht
    linarith only [ht,shift N,mul_le_mul_of_nonneg_left hN hq.le,hlarge,(hi 0).1,(hi N).2]

theorem pos_liminf_of_comparison_iff (I X : ℕ → ℝ) (F c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hi : ∀ n, 0 ≤ I n ∧ I n ≤ 1)
    (ht : Tendsto (fun N : ℕ => X N / (N : ℝ)) atTop (𝓝 (-F)))
    (h : ∀ᶠ N in atTop, c * (∑ n ∈ Finset.range N, I n) ≤ X N ∧
      X N ≤ C * (∑ n ∈ Finset.range N, I n)) :
    F < 0 ↔ 0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, I n) / (N : ℝ)) atTop := by
  rw [pos_liminf_averages_iff I hi]
  constructor
  · intro hF
    obtain ⟨b,hb,hb'⟩ := exists_between (neg_pos.mpr hF)
    refine ⟨b/C,div_pos hb hC,?_⟩
    filter_upwards [h,ht.eventually (lt_mem_nhds hb'),eventually_gt_atTop 0] with N hN hx hpos
    have hl := (lt_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < N)).mp hx
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hC).mpr (hl.le.trans hN.2)
  · rintro ⟨b,hb,H⟩
    apply neg_pos.mp
    apply (mul_pos hc hb).trans_le
    refine ge_of_tendsto ht ?_
    filter_upwards [h,H,eventually_gt_atTop 0] with N hN h1 hn
    rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < N),mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans hN.1

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
