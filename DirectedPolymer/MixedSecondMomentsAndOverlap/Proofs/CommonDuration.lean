module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.MixedWalk
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A2
import Mathlib.Tactic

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

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

open CollisionSecondMoments

theorem trimMeet {d : ℕ+} {h i j : ℕ} (hh : min (h+i) (h+j) = h)
    (x y : LatticeSite d) (a b : PathIncrements d h)
    (c : PathIncrements d i) (e : PathIncrements d j) :
    pathCollisionLocalTimeFromSites x y (Fin.append a c) (Fin.append b e) =
      pathCollisionLocalTimeFromSites x y a b := by
  unfold pathCollisionLocalTimeFromSites
  apply Fintype.sum_equiv (finCongr (hh.trans (min_self h).symm))
  intro k
  have hk : k.val + 1 ≤ h := by omega
  simp only [pathPosition_eq_incrementPrefixSum, Nat.sub_zero, finCongr_apply, Fin.val_cast,
    incrementPrefixSum_append_left a c hk, incrementPrefixSum_append_left b e hk]

noncomputable def twoDurationMoment {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (x y : LatticeSite d) (n l : ℕ) :=
  ∑' a : PathIncrements d n, ∑' b : PathIncrements d l,
    referencePathProbability p a * referencePathProbability p b *
      (1 + χ) ^ pathCollisionLocalTimeFromSites x y a b

theorem reduceDuration {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (x y : LatticeSite d) (n l : ℕ) :
    twoDurationMoment p χ x y n l = mixedMoment x y p χ (min n l) := by
  suffices aux : ∀ h i j : ℕ, min (h+i) (h+j) = h →
      twoDurationMoment p χ x y (h+i) (h+j) = mixedMoment x y p χ h by
    have H := aux (min n l) (n - min n l) (l - min n l) (by omega)
    simpa only [Nat.add_sub_of_le (min_le_left n l), Nat.add_sub_of_le (min_le_right n l)] using H
  intro h i j hh
  unfold twoDurationMoment mixedMoment
  rw [tsum_increment_append h i]
  apply tsum_congr
  intro a
  simp_rw [tsum_increment_append h j]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  simp_rw [trimMeet hh, referencePathProbability_append, ← mixedProduct_eq_power]
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, referencePathProbability_total, mul_one]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, referencePathProbability_total, mul_one]

theorem probPairOne {α β : Type*} (p : PMF α) (q : PMF β) :
    (∑' a, ∑' b, p a * q b * 1) = 1 := by
  simp only [mul_one, ENNReal.tsum_mul_left, PMF.tsum_coe]

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

include hi hl in
theorem productReduction (m n l : ℕ) (x y : LatticeSite d) :
    (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        m (m+n) (Nat.le_add_right m n) x *
        normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        m (m+l) (Nat.le_add_right m l) y ∂P) =
    mixedMoment x y p (normalizedDisorderWeightVariance ν β hExp) (min n l) := by
  let χ := normalizedDisorderWeightVariance ν β hExp
  obtain ⟨ha, _, eq⟩ := normalizedPointToPlane_mul_polymerPairExpectation_lintegral
    p ν β hExp P ω hi hl m (m+n) (m+l) (Nat.le_add_right m n) (Nat.le_add_right m l) x y
    (fun _ _ => 1)
  refine Eq.trans ?_ (reduceDuration p χ x y n l)
  refine Eq.trans (Eq.trans ?_ eq) ?_
  · apply lintegral_congr_ae
    filter_upwards [ha] with η h
    rw [dite_eq_left h.1, dite_eq_left h.2, polymerPairExpectation, probPairOne, mul_one]
  · simp only [mul_one]
    change twoDurationMoment p χ x y (m+n-m) (m+l-m) = _
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

include hi hl in
theorem diagonalReduction (m n : ℕ) (x : LatticeSite d) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        m (m+n) (Nat.le_add_right m n) x)^2 ∂P) =
      collisionMoment p (normalizedDisorderWeightVariance ν β hExp) n := by
  simp_rw [pow_two]
  rw [productReduction p ν β hExp P ω hi hl, min_self]
  have h := (referenceWalkCollisionProbabilityFromSites_identities_and_bound p x x n).2.2.2.2.2
  simp only [mixedMoment, collisionMoment, mixedProduct_eq_power, collisionProduct_eq_power, h]

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
