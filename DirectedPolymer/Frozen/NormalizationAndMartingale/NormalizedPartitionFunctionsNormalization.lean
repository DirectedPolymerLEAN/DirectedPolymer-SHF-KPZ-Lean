-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.AnnealedFreeEnergy
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight
public import DirectedPolymer.RandomEnvironment.NormalizedGibbsFactor
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Martingale.Basic
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
import DirectedPolymer.RandomEnvironment.Providers.NormalizedPartitionFunctionsNormalization

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y =
    pointToPointPartitionFunction p (normalizedGibbsFactor ν β hExp ω) m n hmn x y) ∧
  (normalizedPointToPlanePartitionFunction p ν β hExp ω m n hmn x =
    pointToPlanePartitionFunction p (normalizedGibbsFactor ν β hExp ω) m n hmn x)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
