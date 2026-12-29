module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B1
public import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- On a fixed time interval, normalization multiplies every path weight
by the same positive factor. This cancels in each visit probability. -/
theorem visit_normalization {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (hraw : pointToPlanePartitionFunction p (gibbsFactor β ξ) m n hmn x ≠ ∞)
    (hnorm : pointToPlanePartitionFunction p (normalizedGibbsFactor ν β hExp ξ)
      m n hmn x ≠ ∞)
    (t : Set.Icc m n) (y : LatticeSite d) :
    polymerVisitProbability p (gibbsFactor β ξ) m n hmn x hraw t y =
      polymerVisitProbability p (normalizedGibbsFactor ν β hExp ξ) m n hmn x hnorm t y := by
  have he : (∑' s : PathIncrements d (n - m), if pathPosition m n x s t = y then
        unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ξ) m n hmn x s else 0) =
      ENNReal.ofReal (Real.exp (-((n - m : ℕ) : ℝ) * cgf id ν β)) *
        (∑' s : PathIncrements d (n - m), if pathPosition m n x s t = y then
          unnormalizedPolymerWeight p (gibbsFactor β ξ) m n hmn x s else 0) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun s => ?_
    split_ifs
    · exact unnormalizedPolymerWeight_normalization p ν β hExp ξ m n hmn x s
    · exact (mul_zero _).symm
  rw [visit_as_weight_sum, visit_as_weight_sum, he, ← normalized_pointToPlane_eq,
    DisorderPhases.normalizedPointToPlane_eq_scalar, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
