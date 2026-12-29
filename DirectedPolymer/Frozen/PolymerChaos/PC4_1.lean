-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polymer and pinning chaos. Approved 18 December 2026, PC4_1. -/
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
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight

import DirectedPolymer.PolymerChaos.Providers.PC4_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer
public section


theorem referenceWalkVisitWeight_support_and_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n)
  (x : LatticeSite d) (g : LatticeSite d → ℝ)
  (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
  (A : Finset (ℕ+ × LatticeSite d)),
  let c := referenceWalkVisitWeight p m n hmn x g A
  (∀ a : PathIncrements d (n - m), (pathArrivalSites m n hmn x a).card = n - m) ∧
  Summable (fun a : PathIncrements d (n - m) =>
    (referencePathProbability p a).toReal * |g (pathPosition m n x a ⟨n, hmn, le_rfl⟩)|) ∧
  |c| ≤ ∑' y, (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y| ∧
  (c ≠ 0 → (∀ i ∈ A, m < i.1.val ∧ i.1.val ≤ n) ∧
    Set.InjOn Prod.fst (↑A : Set (ℕ+ × LatticeSite d)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerChaos.Providers.PC4_1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
