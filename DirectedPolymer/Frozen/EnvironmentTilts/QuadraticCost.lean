-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.EnvironmentTilts.Providers.QuadraticCost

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

theorem exists_uniform_finite_environment_tilt_cost_bound : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbsExp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
  ∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (A : Finset ι) (t : ι → ℝ) (ht : ∀ j ∈ A, |t j| ≤ r)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    (∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp (t j * x)) ν ∧
      Integrable (fun x : ℝ => Real.exp (((-γ / (1 - γ)) * t j) * x)) ν) ∧
    ∀ hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) ν,
      Integrable (fun η =>
        Real.rpow (finiteEnvironmentTiltDensity (fun _ : ι => ν) A t hExp
          (fun j => ω j η)) (-γ / (1 - γ))) P ∧
      Real.rpow (∫ η,
        Real.rpow (finiteEnvironmentTiltDensity (fun _ : ι => ν) A t hExp
          (fun j => ω j η)) (-γ / (1 - γ)) ∂P) (1 - γ) ≤
        Real.exp (C * ∑ j ∈ A, (t j) ^ 2)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EnvironmentTilts.exists_uniform_finite_environment_tilt_cost_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
