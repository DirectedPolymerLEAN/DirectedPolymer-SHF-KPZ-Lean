-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Transition-averaged moments. Approved 16 December 2026, M1. -/
module

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance

import DirectedPolymer.TransitionAveragedMoments.Providers.M1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer
public section

theorem normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (s t n : ℕ) (hs : s ≤ n) (ht : t ≤ n) (x y : LatticeSite d),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P
  let W := fun (k : ℕ) (hk : k ≤ n) (z : LatticeSite d) (η : Ω) =>
    ∑' v : LatticeSite d, referenceWalkTransitionProbability p 0 k (Nat.zero_le k) z v *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) k n hk v
  let I := Finset.Icc (max s t + 1) n
  let q := referenceWalkCollisionProbabilityFromSites p x y
  let C := χ * ∑ r ∈ I, q r * b (n - r)
  let X := fun η => (W s hs x η).toReal
  let Y := fun η => (W t ht y η).toReal
  (∫⁻ η, W s hs x η * W t ht y η ∂P) = 1 + C ∧
    ((χ < ⊤ ∨ ∀ r ∈ I, q r = 0) →
      C < ⊤ ∧ Integrable (fun η => X η * Y η) P ∧ cov[X, Y; P] = C.toReal)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.TransitionAveragedMoments.Providers.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
