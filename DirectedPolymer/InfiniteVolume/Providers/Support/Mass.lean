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
public import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma normalizedMass {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (m N : ℕ) (h : m ≤ N) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) m N h x ≠ ∞)
    (b : PathIncrements d (N-m)) :
    polymerMeasure p (gibbsFactor β ξ) m N h x hf b =
      unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ξ) m N h x b /
        normalizedPointToPlanePartitionFunction p ν β hExp ξ m N h x := by
  rw [polymerMeasure, PMF.normalize_apply, ← pointToPlanePartitionFunction_eq_tsum,
    unnormalizedPolymerWeight_normalization, normalizedPointToPlanePartitionFunction]
  simp only [normalizedPointToPointPartitionFunction, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top]
  rfl

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
