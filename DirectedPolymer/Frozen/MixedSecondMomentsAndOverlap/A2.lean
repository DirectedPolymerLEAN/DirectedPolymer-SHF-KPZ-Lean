-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4
import DirectedPolymer.MixedSecondMomentsAndOverlap.Providers.A2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem normalizedPointToPlane_mul_polymerPairExpectation_lintegral : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n l : ℕ) (hmn : m ≤ n) (hml : m ≤ l) (x y : LatticeSite d)
  (f : PathIncrements d (n - m) → PathIncrements d (l - m) → ℝ≥0∞),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
  let U : Ω → ℝ≥0∞ := fun η =>
    if hx : pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then
      if hy : pointToPlanePartitionFunction p (w η) m l hml y ≠ ∞ then
        polymerPairExpectation p (w η) m n l hmn hml x y hx hy f
      else 0
    else 0
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ ∧
    pointToPlanePartitionFunction p (w η) m l hml y ≠ ∞) ∧
  AEMeasurable U P ∧
  (∫⁻ η, W η m n hmn x * W η m l hml y * U η ∂P) =
    ∑' a, ∑' b, referencePathProbability p a * referencePathProbability p b *
      f a b * (1 + χ) ^ pathCollisionLocalTimeFromSites x y a b
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers.normalizedPointToPlane_mul_polymerPairExpectation_lintegral
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
