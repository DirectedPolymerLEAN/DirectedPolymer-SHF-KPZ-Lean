module

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def referenceWalkCollisionGreenFunctionFromSites {d : ℕ+}
    (p : PMF (LatticeSite d)) (x y : LatticeSite d) : ℝ≥0∞ :=
  ∑' k : ℕ+, referenceWalkCollisionProbabilityFromSites p x y (k : ℕ)

end
end DirectedPolymer
