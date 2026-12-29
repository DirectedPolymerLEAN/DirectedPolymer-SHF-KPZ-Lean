-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polymer and pinning chaos. Approved 18 December 2026, PC4_2. -/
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

import DirectedPolymer.PolymerChaos.Providers.PC4_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer
public section


theorem referenceWalkVisitWeight_eq_prod_transition : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n)
  (x : LatticeSite d) (g : LatticeSite d → ℝ)
  (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
  (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d),
  let t := fun j : ℕ => if j = 0 then m else (a (j - 1)).1.val
  let z := fun j : ℕ => if j = 0 then x else (a (j - 1)).2
  (∀ j < k, t j < t (j + 1)) → t k ≤ n →
  let q := fun (r : ℕ) (y z : LatticeSite d) =>
    (referenceWalkTransitionProbability p 0 r (Nat.zero_le r) y z).toReal
  let Q := ∏ j ∈ Finset.range k, q (t (j + 1) - t j) (z j) (z (j + 1))
  (Q ≠ 0 → Summable (fun y => q (n - t k) (z k) y * |g y|)) ∧
  referenceWalkVisitWeight p m n hmn x g ((Finset.range k).image a) =
    if Q = 0 then 0 else Q * ∑' y, q (n - t k) (z k) y * g y
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerChaos.Providers.PC4_2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
