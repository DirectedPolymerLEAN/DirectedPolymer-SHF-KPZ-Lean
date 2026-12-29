-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
public import DirectedPolymer.RandomEnvironment.PathTiltedDisorderMeasure

import DirectedPolymer.Spine.Providers.S1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem sizeBiasedPathDisorderMeasure_apply_singleton_prod : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (E : Set Ω) (hE : MeasurableSet E),
  sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x ({a} ×ˢ E) =
    referencePathProbability p a *
      pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a E
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Spine.Providers.sizeBiasedPathDisorderMeasure_apply_singleton_prod
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
