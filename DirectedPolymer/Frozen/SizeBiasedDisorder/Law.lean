-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProviders.Law

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
set_option linter.unusedVariables false
public section

theorem sizeBiasedDisorderMeasure_spec : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let Ptilde : Measure Ω := sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
  let W : Ω → ℝ≥0∞ := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x
  IsProbabilityMeasure Ptilde ∧
    ∀ A : Set Ω, MeasurableSet A →
      Ptilde A = (∫⁻ η in A, W η ∂P) ∧
      Ptilde A = ENNReal.ofReal (∫ η in A, (W η).toReal ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.SizeBiasedDisorder.sizeBiasedDisorderMeasure_spec
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
