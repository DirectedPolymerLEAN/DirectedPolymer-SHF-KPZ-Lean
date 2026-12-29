module

public import DirectedPolymer.PolynomialChaos
public import DirectedPolymer.RandomEnvironment
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.Renewal.RenewalCount
public import DirectedPolymer.Renewal.RenewalMassFunction
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Lattice.Fold

public import DirectedPolymer.PolymerChaos.PathArrivalSites

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer
public section

@[expose] public noncomputable def referenceWalkVisitWeight {d : ℕ+}
    (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (g : LatticeSite d → ℝ) (A : Finset (ℕ+ × LatticeSite d)) : ℝ :=
  ∑' a : PathIncrements d (n - m),
    if A ⊆ pathArrivalSites m n hmn x a then
      (referencePathProbability p a).toReal * g (pathPosition m n x a ⟨n, hmn, le_rfl⟩)
    else 0

end
end DirectedPolymer
