module

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import DirectedPolymer.TransitionAveragedMoments.Providers.Support.Integrability
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.TransitionAveragedMoments.Providers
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
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw s t n hs ht x y σSq b Z I Q C X Y
  have h := mixed_prefix_moment p ν β hExp P ω hIndep hLaw s t n hs ht x y
  refine ⟨h, fun hfin => ?_⟩
  have hc := collision_sum_finite p ν β hExp P ω hIndep hLaw I n x y hfin
  exact ⟨hc, covariance_of_unit_means (prefix_mean p ν β hExp P ω hIndep hLaw s n hs x)
    (prefix_mean p ν β hExp P ω hIndep hLaw t n ht y) h hc⟩

end
end DirectedPolymer.Internal.TransitionAveragedMoments.Providers
