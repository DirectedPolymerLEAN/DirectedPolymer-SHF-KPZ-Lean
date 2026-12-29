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

noncomputable def pathCollisionLocalTimeFromSites {d : ℕ+} {n l : ℕ}
    (x y : LatticeSite d) (a : PathIncrements d n) (b : PathIncrements d l) : ℕ :=
  ∑ j : Fin (min n l),
    if pathPosition 0 n x a
        ⟨j.val + 1, Nat.zero_le _, (Nat.succ_le_of_lt j.isLt).trans (min_le_left n l)⟩ =
       pathPosition 0 l y b
        ⟨j.val + 1, Nat.zero_le _, (Nat.succ_le_of_lt j.isLt).trans (min_le_right n l)⟩
    then 1 else 0

end
end DirectedPolymer
