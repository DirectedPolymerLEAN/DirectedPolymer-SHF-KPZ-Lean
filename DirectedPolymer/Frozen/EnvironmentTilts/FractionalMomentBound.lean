-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.EnvironmentTilts.Providers.FractionalMomentBound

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

theorem integrable_rpow_and_integral_rpow_le_finite_environment_tilt : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  ∀ (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hCostExp : ∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp (((-γ / (1 - γ)) * t j) * x)) (ν j))
    (X : Ω → ℝ) (hXnonneg : ∀ᵐ η ∂P, 0 ≤ X η)
    (hX : Integrable X (P.tilted (fun η => ∑ j ∈ A, t j * ω j η))),
  Integrable (fun η => Real.rpow (X η) γ) P ∧
  (∫ η, Real.rpow (X η) γ ∂P) ≤
    Real.exp ((1 - γ) * ∑ j ∈ A,
      (cgf id (ν j) ((-γ / (1 - γ)) * t j) +
        (γ / (1 - γ)) * cgf id (ν j) (t j))) *
    Real.rpow (∫ η, X η ∂(P.tilted (fun η => ∑ j ∈ A, t j * ω j η))) γ
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EnvironmentTilts.integrable_rpow_and_integral_rpow_le_finite_environment_tilt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
