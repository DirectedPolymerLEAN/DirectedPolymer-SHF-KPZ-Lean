-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polymer and pinning chaos. Approved 18 December 2026, PC4_3. -/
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

import DirectedPolymer.PolymerChaos.Providers.PC4_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer
public section


theorem normalizedDisorderWeight_sub_one_independent_moments : (
∀ {ι : Type uι} {Ω : Type u} [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  iIndepFun ξ P ∧ (∀ i, MemLp (ξ i) 2 P) ∧ (∀ i, ∫ η, ξ i η ∂P = 0) ∧
    (∀ i, ∫ η, ξ i η ^ 2 ∂P = σSq)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerChaos.Providers.PC4_3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
