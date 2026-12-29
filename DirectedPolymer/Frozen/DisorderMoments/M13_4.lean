-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Higher moments of normalized disorder weights and partition functions. Approved 21 December 2026, M13_4. -/
module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import DirectedPolymer.DisorderMoments.Providers.M13_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer
public section

theorem normalizedDisorderWeightVariance_tendsto_div_sq : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let σSq := fun i => normalizedDisorderWeightVariance ν (β i) (hExp i)
  (∀ᶠ i in l, σSq i < ⊤) ∧
  Tendsto σSq l (𝓝 0) ∧
  (MemLp id 2 ν → Tendsto (fun i => (σSq i).toReal / β i ^ 2) l (𝓝 (Var[id; ν]))) ∧
  (¬ MemLp id 2 ν → Tendsto (fun i => (σSq i).toReal / β i ^ 2) l atTop)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.DisorderMoments.Providers.M13_4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
