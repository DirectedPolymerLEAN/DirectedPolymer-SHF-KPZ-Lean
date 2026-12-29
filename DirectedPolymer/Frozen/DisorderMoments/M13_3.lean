-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Higher moments of normalized disorder weights and partition functions. Approved 21 December 2026, M13_3. -/
module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import DirectedPolymer.DisorderMoments.Providers.M13_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer
public section

theorem normalizedDisorderWeight_sub_one_tendsto_Lp : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (h : ℝ) (hh : 1 ≤ h) (ht : Integrable (fun r : ℝ => (max (-r) 0) ^ h) ν)
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let ξ := fun i r => (normalizedDisorderWeight ν (β i) (hExp i) r).val - 1
  let μ := ∫ r, r ∂ν
  (∀ᶠ i in l, MemLp (ξ i) (ENNReal.ofReal h) ν) ∧
  Tendsto (fun i => cgf id ν (β i) / β i) l (𝓝 μ) ∧
  (∀ᵐ r ∂ν, Tendsto (fun i => ξ i r / β i) l (𝓝 (r - μ))) ∧
  Tendsto (fun i => eLpNorm (fun r => ξ i r / β i - (r - μ))
    (ENNReal.ofReal h) ν) l (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.DisorderMoments.Providers.M13_3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
