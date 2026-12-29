-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.EnvironmentTilts.Providers.DensityMoments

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

theorem integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  ∀ (q : ℝ)
    (hqExp : ∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp ((q * t j) * x)) (ν j)),
  Integrable (fun η => Real.rpow (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) q) P ∧
  (∫ η, Real.rpow (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) q ∂P) =
    Real.exp (∑ j ∈ A, (cgf id (ν j) (q * t j) - q * cgf id (ν j) (t j)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EnvironmentTilts.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
