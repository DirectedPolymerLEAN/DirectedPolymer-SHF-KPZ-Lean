module

import DirectedPolymer.EnvironmentTilts.Proofs.Normalization


public import DirectedPolymer.RandomEnvironment.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace DirectedPolymer.Internal.EnvironmentTilts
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
) := by
  exact @density_normalization

end
end DirectedPolymer.Internal.EnvironmentTilts
