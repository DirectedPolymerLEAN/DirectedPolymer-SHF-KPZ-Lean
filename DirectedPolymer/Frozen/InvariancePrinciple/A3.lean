-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Invariance principle at weak disorder. Approved 21 December 2026, A3. -/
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

import DirectedPolymer.InvariancePrinciple.Providers.A3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem weightedPathExpectation_increment_mono : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
  (F G : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F) (hG : Measurable G)
  (h0 : ∀ b, 0 ≤ F b) (hFG : ∀ b, F b ≤ G b)
  (hIntG : Integrable G (referenceWalkIncrementLaw p)),
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  (∫ η, |W η N F - W η m F| ∂P) ≤ ∫ η, |W η N G - W η m G| ∂P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.InvariancePrinciple.Providers.A3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
