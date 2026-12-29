-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Invariance principle at weak disorder. Approved 21 December 2026, A1. -/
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

import DirectedPolymer.InvariancePrinciple.Providers.A1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem integral_mul_ge_of_monotone_infinitePi : (
∀ {ι : Type u} [Countable ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (f g : (ι → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
  (hfm : Monotone f) (hgm : Monotone g)
  (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y),
  let P := Measure.infinitePi μ
  Integrable f P → Integrable g P → Integrable (fun y => f y * g y) P →
    (∫ y, f y ∂P) * (∫ y, g y ∂P) ≤ ∫ y, f y * g y ∂P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.InvariancePrinciple.Providers.A1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
