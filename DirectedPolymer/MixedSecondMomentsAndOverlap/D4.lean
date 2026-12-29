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

noncomputable def polymerPairExpectation {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n l : ℕ) (hmn : m ≤ n) (hml : m ≤ l) (x y : LatticeSite d)
    (hx : pointToPlanePartitionFunction p w m n hmn x ≠ ∞)
    (hy : pointToPlanePartitionFunction p w m l hml y ≠ ∞)
    (f : PathIncrements d (n - m) → PathIncrements d (l - m) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, ∑' b, polymerMeasure p w m n hmn x hx a *
    polymerMeasure p w m l hml y hy b * f a b

end
end DirectedPolymer
