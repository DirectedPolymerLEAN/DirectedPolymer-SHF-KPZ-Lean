module

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def referenceWalkCollisionProbabilityFromSites {d : ℕ+}
    (p : PMF (LatticeSite d)) (x y : LatticeSite d) (k : ℕ) : ℝ≥0∞ :=
  ∑' z : LatticeSite d,
    referenceWalkTransitionProbability p 0 k (Nat.zero_le k) x z *
    referenceWalkTransitionProbability p 0 k (Nat.zero_le k) y z

end
end DirectedPolymer
