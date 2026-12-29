module

public import DirectedPolymer.RandomEnvironment.AnnealedFreeEnergy
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight
public import DirectedPolymer.RandomEnvironment.NormalizedGibbsFactor
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Martingale.Basic
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction

import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem normalizedPointToPointPartitionFunction_first_moment : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  Measurable (fun η =>
    normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η) m n hmn x y) ∧
  (∫⁻ η, normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x y ∂P) = referenceWalkTransitionProbability p m n hmn x y ∧
  ∀ᵐ η ∂P, normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x y ≠ ∞
) := by
  exact pointToPoint_first_moment

end
end DirectedPolymer.Internal
