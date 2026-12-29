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

import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y =
    pointToPointPartitionFunction p (normalizedGibbsFactor ν β hExp ω) m n hmn x y) ∧
  (normalizedPointToPlanePartitionFunction p ν β hExp ω m n hmn x =
    pointToPlanePartitionFunction p (normalizedGibbsFactor ν β hExp ω) m n hmn x)
) := by
  intro d p ν hν β hExp ω m n hmn x y
  exact ⟨normalized_pointToPoint_eq p ν β hExp ω m n hmn x y,
    normalized_pointToPlane_eq p ν β hExp ω m n hmn x⟩

end
end DirectedPolymer.Internal
