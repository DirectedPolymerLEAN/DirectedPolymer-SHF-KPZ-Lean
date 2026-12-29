-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.EnvironmentTilts.Providers.CoordinateLaws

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

theorem iIndepFun_and_identDistrib_finite_environment_tilt : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  iIndepFun ω (P.tilted (fun η => ∑ j ∈ A, t j * ω j η)) ∧
  ∀ j, IdentDistrib (ω j) id (P.tilted (fun η => ∑ j ∈ A, t j * ω j η))
    (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EnvironmentTilts.iIndepFun_and_identDistrib_finite_environment_tilt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
