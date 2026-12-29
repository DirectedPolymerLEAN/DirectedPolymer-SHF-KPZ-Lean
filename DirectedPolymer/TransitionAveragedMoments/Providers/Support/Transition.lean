module

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A7
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.TransitionConcatenation
public import DirectedPolymer.SpatialLogVariance.Providers.Support.Pair
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A4
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.TransitionAveragedMoments
public section

open Internal.SpatialLogVariance Internal.MixedSecondMomentsAndOverlap.Proofs
open Internal.ReferenceWalkEstimates
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

/-- Average a meeting probability over independent starting positions after a free prefix.
There is no symmetry or finite support hypothesis on the increments. -/
theorem meeting_after_free_prefix (s k : ℕ) (x y : LatticeSite d) :
    let q := fun r => referenceWalkTransitionProbability p 0 r (Nat.zero_le r)
    (∑' v, ∑' w, q s x v * q s y w * referenceWalkCollisionProbabilityFromSites p v w k) =
      referenceWalkCollisionProbabilityFromSites p x y (s+k) := by
  intro q
  have h (a z : LatticeSite d) : q (s + k) a z = ∑' v, q s a v * q k v z := by
    refine (referenceWalkTransitionProbability_concatenation p 0 s (s+k) (Nat.zero_le _)
      (Nat.le_add_right _ _) a z).trans ?_
    refine tsum_congr fun v => congrArg (q s a v * ·) ?_
    simp only [q, transition_eq_endpointProbability, Nat.add_sub_cancel_left, Nat.sub_zero]
  change (∑' v, ∑' w, q s x v * q s y w * ∑' z, q k v z * q k w z) =
    ∑' z, q (s+k) x z * q (s+k) y z
  simp_rw [← ENNReal.tsum_mul_left]
  have swap (v : LatticeSite d) :
      (∑' w, ∑' z, q s x v * q s y w * (q k v z * q k w z)) =
        ∑' z, ∑' w, q s x v * q s y w * (q k v z * q k w z) := ENNReal.tsum_comm
  simp_rw [swap]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [h, h, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun v => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => mul_mul_mul_comm _ _ _ _

include hIndep hLaw in
/-- With a common free prefix, A7 applies to the two transition laws at its end. -/
theorem common_prefix_moment (s n : ℕ) (hs : s ≤ n) (x y : LatticeSite d) :
  let σSq := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P
  let Z := fun (k : ℕ) (hk : k ≤ n) (z : LatticeSite d) (η : Ω) =>
    ∑' v : LatticeSite d, referenceWalkTransitionProbability p 0 k (Nat.zero_le k) z v *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) k n hk v
  (∫⁻ η, Z s hs x η * Z s hs y η ∂P) =
    1 + σSq * ∑ r ∈ Finset.Icc (s + 1) n,
      referenceWalkCollisionProbabilityFromSites p x y r * b (n-r) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hs
  intro σSq b Z
  let π : LatticeSite d → PMF (LatticeSite d) := fun z =>
    ⟨referenceWalkTransitionProbability p 0 s (Nat.zero_le _) z, transition_mass p z s⟩
  have h := normalizedPointToPlane_averaged_mixed_second_moment
    p ν β hExp P ω hIndep hLaw s (π x) (π y) l l
  simp only [min_self] at h
  refine h.trans ?_
  refine congrArg (fun z => 1 + σSq * z) ?_
  apply Finset.sum_bij (fun k _ => s + k)
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · exact fun i _ j _ he => Nat.add_left_cancel he
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    exact ⟨r-s, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro k _
    refine congrArg₂ (· * ·) (meeting_after_free_prefix p s k x y) ?_
    rw [Nat.add_sub_add_left]
    have hd := diagonalReduction p ν β hExp P ω hIndep hLaw 0 (l-k) 0
    simp only [Nat.zero_add] at hd
    exact (diagonalReduction p ν β hExp P ω hIndep hLaw s (l-k) 0).trans hd.symm

include hIndep hLaw in
/-- Only arrivals after both cutoffs can be weighted twice. -/
theorem mixed_prefix_moment (s t n : ℕ) (hs : s ≤ n) (ht : t ≤ n) (x y : LatticeSite d) :
  let σSq := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P
  let Z := fun (k : ℕ) (hk : k ≤ n) (z : LatticeSite d) (η : Ω) =>
    ∑' v : LatticeSite d, referenceWalkTransitionProbability p 0 k (Nat.zero_le k) z v *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) k n hk v
  (∫⁻ η, Z s hs x η * Z t ht y η ∂P) =
    1 + σSq * ∑ r ∈ Finset.Icc (max s t + 1) n,
      referenceWalkCollisionProbabilityFromSites p x y r * b (n-r) := by
  intro σSq b Z
  have hu := max_le hs ht
  have h₁ := smoothed_pair_moment p ν β hExp P ω hIndep hLaw x y s t n hs ht
  have h₂ := smoothed_pair_moment p ν β hExp P ω hIndep hLaw x y (max s t) (max s t) n hu hu
  have e : (∫⁻ η, Z s hs x η * Z t ht y η ∂P) =
      (∫⁻ η, Z (max s t) hu x η * Z (max s t) hu y η ∂P) :=
    h₁.trans (by simpa only [max_self] using h₂.symm)
  exact e.trans (common_prefix_moment p ν β hExp P ω hIndep hLaw (max s t) n hu x y)

end
end DirectedPolymer.Internal.TransitionAveragedMoments
