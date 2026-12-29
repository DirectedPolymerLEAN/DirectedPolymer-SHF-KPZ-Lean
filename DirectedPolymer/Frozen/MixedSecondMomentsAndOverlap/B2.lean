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
import DirectedPolymer.MixedSecondMomentsAndOverlap.Providers.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem normalizedPointToPlane_weighted_collision_exponential_moment_iSup : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (a : ℝ) (ha : 0 ≤ a),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let U : ℝ → ℕ → Ω → ℝ≥0∞ := fun t n η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 n (Nat.zero_le _) x ≠ ∞ then
      polymerPairExpectation p (w η) 0 n n (Nat.zero_le _) (Nat.zero_le _) x x hf hf
        (fun s s' => ENNReal.ofReal (Real.exp (t * (pathCollisionLocalTime n s s' : ℝ))))
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let M : ℕ → ℝ≥0∞ := fun n => ∫⁻ η, (W n η) ^ 2 * U a n η ∂P
  (∀ᵐ η ∂P, ∀ n, 0 < W n η ∧ W n η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 n (Nat.zero_le _) x ≠ ∞ ∧
    1 ≤ U a n η ∧ U a n η ≤ ENNReal.ofReal (Real.exp (a * (n : ℝ)))) ∧
  (∀ n, AEMeasurable (U a n) P) ∧
  (∀ n, M n = ∑' s : PathIncrements d n, ∑' s' : PathIncrements d n,
    referencePathProbability p s * referencePathProbability p s' *
      (1 + χa) ^ pathCollisionLocalTime n s s') ∧
  Monotone M ∧ (⨆ n, M n) = (1 - χa * G)⁻¹
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers.normalizedPointToPlane_weighted_collision_exponential_moment_iSup
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
