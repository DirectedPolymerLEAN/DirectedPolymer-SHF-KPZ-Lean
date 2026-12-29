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
import DirectedPolymer.RandomEnvironment.Providers.NormalizedDisorderWeightMeanOne

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem normalizedDisorderWeight_mean_one : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  annealedFreeEnergy ν β = (cgf id ν β : EReal) ∧
  Integrable (fun r => (normalizedDisorderWeight ν β hExp r).val) ν ∧
  (∫ r, (normalizedDisorderWeight ν β hExp r).val ∂ν) = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.normalizedDisorderWeight_mean_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
