-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Higher moments of normalized disorder weights and partition functions. Approved 21 December 2026, M13_1. -/
module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import DirectedPolymer.DisorderMoments.Providers.M13_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer
public section

theorem normalizedDisorderWeight_real_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (h : ℝ),
  let W := fun r => (normalizedDisorderWeight ν β hExp r).val
  let M := ∫⁻ r, (ENNReal.ofReal (W r)) ^ h ∂ν
  (M < ⊤ ↔ Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν) ∧
  (Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν →
    M = ENNReal.ofReal (Real.exp (cgf id ν (h * β) - h * cgf id ν β))) ∧
  (0 < h → (MemLp (fun r => W r - 1) (ENNReal.ofReal h) ν ↔ M < ⊤))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.DisorderMoments.Providers.M13_1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
