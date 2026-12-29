-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Higher moments of normalized disorder weights and partition functions. Approved 21 December 2026, M13_2. -/
module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import DirectedPolymer.DisorderMoments.Providers.M13_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer
public section

theorem normalizedDisorderWeight_mixed_centered_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type uι} (s : Finset ι) (β : ι → ℝ)
  (hs : ∀ A ∈ s.powerset, Integrable (fun r : ℝ => Real.exp ((∑ i ∈ A, β i) * r)) ν),
  let X := fun r : ℝ => ∏ i ∈ s, (Real.exp (β i * r - cgf id ν (β i)) - 1)
  Integrable X ν ∧ (∫ r, X r ∂ν) =
    ∑ A ∈ s.powerset, (-1 : ℝ) ^ (s.card - A.card) *
      Real.exp (cgf id ν (∑ i ∈ A, β i) - ∑ i ∈ A, cgf id ν (β i))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.DisorderMoments.Providers.M13_2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
