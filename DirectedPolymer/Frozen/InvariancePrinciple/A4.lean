-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Invariance principle at weak disorder. Approved 21 December 2026, A4. -/
module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath

import DirectedPolymer.InvariancePrinciple.Providers.A4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem weightedPathExpectation_one_and_polymerExpectation_cylinder : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let w := fun j => (normalizedGibbsFactor ν β hExp ξ j).val
    ∀ (N : ℕ),
      0 < weightedPathExpectation p w x N (fun _ => 1) ∧
      ENNReal.ofReal (weightedPathExpectation p w x N (fun _ => 1)) =
        normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 N (Nat.zero_le _) x ∧
      ∀ (n : ℕ) (hnN : n ≤ N) (a : PathIncrements d (n - 0)),
        ∃ hf : pointToPlanePartitionFunction p (gibbsFactor β ξ)
          0 N ((Nat.zero_le n).trans hnN) x ≠ ∞,
        ENNReal.ofReal (polymerExpectation p w x N
          ({b | ∀ i : Fin (n - 0), b i.val = a i}.indicator (fun _ => 1))) =
          polymerPrefixProbability p (gibbsFactor β ξ) 0 n N (Nat.zero_le _) hnN x hf a
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.InvariancePrinciple.Providers.A4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
