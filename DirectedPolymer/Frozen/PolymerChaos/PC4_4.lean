-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polymer and pinning chaos. Approved 18 December 2026, PC4_4. -/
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

import DirectedPolymer.PolymerChaos.Providers.PC4_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer
public section


theorem normalizedPointToPlane_hasPolynomialChaos : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let Z := fun x η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x
  let ψ := referenceWalkVisitWeight p m n hmn x (fun _ => 1)
  (∀ᵐ η ∂P, Z x η < ⊤) ∧
  HasPolynomialChaos P ξ ψ (fun η => (Z x η).toReal) ∧
  (∀ A : Finset (ℕ+ × LatticeSite d), A.card > n - m → ψ A = 0) ∧
  (∀ (k : ℕ) (a : ℕ → ℕ+ × LatticeSite d),
    let t := fun j : ℕ => if j = 0 then m else (a (j - 1)).1.val
    let z := fun j : ℕ => if j = 0 then x else (a (j - 1)).2
    (∀ j < k, t j < t (j + 1)) → t k ≤ n →
    ψ ((Finset.range k).image a) =
      ∏ j ∈ Finset.range k, (referenceWalkTransitionProbability p 0 (t (j + 1) - t j)
        (Nat.zero_le _) (z j) (z (j + 1))).toReal)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerChaos.Providers.PC4_4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
