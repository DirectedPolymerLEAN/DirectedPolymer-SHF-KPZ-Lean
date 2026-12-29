-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderProviders.ProbabilityAndPathMarginal

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem sizeBiasedPathDisorderMeasure_spec : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let J : Measure (PathIncrements d (N - m) × Ω) :=
    sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  IsProbabilityMeasure J ∧
    Measure.map Prod.fst J =
      Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.SizeBiasedPathDisorder.sizeBiasedPathDisorderMeasure_spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
