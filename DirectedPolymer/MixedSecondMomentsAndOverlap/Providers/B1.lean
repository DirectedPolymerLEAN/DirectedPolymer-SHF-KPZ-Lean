module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.B1

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers
@[expose] public section

theorem exists_positive_collision_tilt_iff : (
∀ (χ G : ℝ≥0∞),
  (∃ a : ℝ, 0 < a ∧ ((1 + χ) * ENNReal.ofReal (Real.exp a) - 1) * G < 1) ↔
    G < ⊤ ∧ χ * G < 1
) :=
  @DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs.exists_positive_collision_tilt_iff

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers
