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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Cylinders
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA2
public import DirectedPolymer.InfiniteVolume.Providers.Support.Restriction
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma position_law {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (h : m ≤ n) (y z : LatticeSite d)
    (ρ : Measure (ℕ → LatticeSite d))
    (hc : ∀ a : Fin (n-m) → LatticeSite d,
      ρ {b | ∀ i : Fin (n-m), b i.val = a i} =
        infiniteVolumePolymerPrefixProbability p ν β e ξ m n h y a) :
    ρ {b | y + ∑ i ∈ Finset.range (n-m), b i = z} =
      infiniteVolumePolymerTransitionProbability p ν β e ξ m n h y z := by
  let S := {a : Fin (n-m) → LatticeSite d | pathPosition m n y a ⟨n,h,le_rfl⟩ = z}
  have hs : MeasurableSet S := Set.to_countable S |>.measurableSet
  have pre : {b : ℕ → LatticeSite d | y + ∑ i ∈ Finset.range (n-m), b i = z} =
      firstSteps (n-m) ⁻¹' S := by
    ext b
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, pathPosition_endpoint m n h,
      firstSteps, Fin.sum_univ_eq_sum_range]
  rw [pre, ← Measure.map_apply (measurable_firstSteps _) hs,
    ← Measure.tsum_indicator_apply_singleton _ _ hs,
    infiniteVolumePolymerTransitionProbability, normalized_pointToPoint_eq,
    pointToPointPartitionFunction, div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  simp only [Set.indicator, S, Set.mem_ofPred_eq, steps_singleton, hc,
    infiniteVolumePolymerPrefixProbability, div_eq_mul_inv]
  split
  · rename_i he
    rw [he]
  · simp

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
