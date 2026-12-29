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
import DirectedPolymer.RandomEnvironment.Providers.NormalizedPointToPlaneMartingaleProperty

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_martingale_property : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (∀ n : ℕ, Measurable[(disorderFiltration ω hMeas) n]
    (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x)) ∧
  ∀ i n : ℕ, i ≤ n →
    condLExp ((disorderFiltration ω hMeas) i) P
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) =ᵐ[P]
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 i (Nat.zero_le i) x)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.normalizedPointToPlanePartitionFunction_martingale_property
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
