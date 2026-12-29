-- FROZEN_ANCHOR_PREFIX_BEGIN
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
import DirectedPolymer.RandomEnvironment.Providers.NormalizedPointToPlaneFirstMoment

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_first_moment : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  Measurable (fun η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x) ∧
  (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) = 1 ∧
  ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ≠ ∞
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.normalizedPointToPlanePartitionFunction_first_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
