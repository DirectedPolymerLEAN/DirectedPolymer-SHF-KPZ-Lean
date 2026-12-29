-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Renewal moments. Approved 16 December 2026, M5_2. -/
module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Floor.Ring

import DirectedPolymer.RenewalMoments.Providers.M5_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uΩ
namespace DirectedPolymer
public section

theorem normalizedPointToPlane_second_moments_eq_renewal_sums : (
∀ {d : ℕ+} {Ω : Type uΩ} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (s t : ℕ) (hs : s ≤ t) (x : LatticeSite d),
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  let u := fun r : ℕ => (referenceWalkCollisionProbability p r).toReal
  let U := fun j : ℕ =>
    renewalMassFunction (fun _ r => σSq * u (r : ℕ)) 0 j (Nat.zero_le j)
  let b := fun j : ℕ => ∑ k ∈ Finset.range (j + 1), U k
  let Z := fun η : Ω =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 t (Nat.zero_le t) x
  let Zhat := fun η : Ω =>
    ∑' y : LatticeSite d, referenceWalkTransitionProbability p 0 s (Nat.zero_le s) x y *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) s t hs y
  MemLp (fun η => (Z η).toReal) 2 P ∧ MemLp (fun η => (Zhat η).toReal) 2 P ∧
  (∫⁻ η, (Z η) ^ 2 ∂P) = ENNReal.ofReal (b t) ∧
  (∫⁻ η, (Zhat η) ^ 2 ∂P) =
    ENNReal.ofReal (1 + σSq * ∑ r ∈ Finset.Icc (s + 1) t, u r * b (t - r)) ∧
  (∫ η, (Z η).toReal ^ 2 ∂P) = b t ∧
  (∫ η, (Zhat η).toReal ^ 2 ∂P) =
    1 + σSq * ∑ r ∈ Finset.Icc (s + 1) t, u r * b (t - r)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalMoments.Providers.normalizedPointToPlane_second_moments_eq_renewal_sums
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
