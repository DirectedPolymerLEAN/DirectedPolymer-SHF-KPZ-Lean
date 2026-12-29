module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.FiniteVisitSums
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open Finset

variable {E : Type} (p : ℕ+ → ℕ → E → ℝ) (q : ℕ → E → ℝ)
    (hp : ∀ N k z, 0 ≤ p N k z ∧ p N k z ≤ 1) (hq : ∀ k z, 0 ≤ q k z ∧ q k z ≤ 1)
    (hv : ∀ k, Tendsto (fun N => ∑' z, ENNReal.ofReal |p N k z - q k z|) atTop (𝓝 0))

include hp hq hv in
lemma identify_total
    (hlate : Tendsto (fun m => ⨆ N : ℕ+, ∑ k ∈ Ico m N.val,
      ∑' z, ENNReal.ofReal (p N k z ^ 2)) atTop (𝓝 0))
    {L : ℝ≥0∞}
    (ht : Tendsto (fun N : ℕ+ => ∑ k ∈ range N.val,
      ∑' z, ENNReal.ofReal (p N k z ^ 2)) atTop (𝓝 L)) :
    (∑' k, ∑' z, ENNReal.ofReal (q k z ^ 2)) = L := by
  let P (N : ℕ+) (k : ℕ) := ∑' z, ENNReal.ofReal (p N k z ^ 2)
  let Q (k : ℕ) := ∑' z, ENNReal.ofReal (q k z ^ 2)
  let b (m : ℕ) := ⨆ N : ℕ+, ∑ k ∈ Ico m N.val, P N k
  let err (N : ℕ+) (k : ℕ) := 2 * ∑' z, ENNReal.ofReal |p N k z - q k z|
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m => ?_
    have h := ht.add (early_error p q hv (range m))
    rw [add_zero] at h
    apply ge_of_tendsto h
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop m)] with N hn
    have hu : (∑ k ∈ range m, Q k) ≤
        (∑ k ∈ range m, P N k) + ∑ k ∈ range m, err N k := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      simpa only [Q, P, err, abs_sub_comm] using compare_squares (q k) (p N k) (hq k) (hp N k)
    exact hu.trans (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun _ _ _ => bot_le)) le_rfl)
  · have hu := (tendsto_const_nhds (x := ∑' k, Q k)).add hlate
    rw [add_zero] at hu
    apply ge_of_tendsto hu
    refine Eventually.of_forall fun m => ?_
    have hj := (tendsto_const_nhds (x := (∑' k, Q k) + b m)).add (early_error p q hv (range m))
    rw [add_zero] at hj
    apply le_of_tendsto_of_tendsto ht hj
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop m)] with N hn
    have hs : (∑ k ∈ range m, P N k) ≤
        (∑ k ∈ range m, Q k) + ∑ k ∈ range m, err N k := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun k _ => compare_squares _ _ (hp N k) (hq k)
    change (∑ k ∈ range N.val, P N k) ≤ (∑' k, Q k) + b m + ∑ k ∈ range m, err N k
    rw [← sum_range_add_sum_Ico _ hn, add_right_comm (∑' k, Q k)]
    exact add_le_add (hs.trans (add_le_add (ENNReal.sum_le_tsum _) le_rfl)) (le_iSup (fun j : ℕ+ => ∑ k ∈ Ico m j.val, P j k) N)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
