-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.EnvironmentTilts.Providers.DensityNormalization

public import DirectedPolymer.RandomEnvironment.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace DirectedPolymer
public section

theorem integrable_finiteEnvironmentTiltDensity_and_integral_eq_one : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  Integrable (fun η => finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) P ∧
  (∫ η, finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η) ∂P) = 1
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EnvironmentTilts.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
