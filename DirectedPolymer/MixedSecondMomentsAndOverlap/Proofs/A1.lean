module
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentitiesConvolution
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

open DirectedPolymer.ReferenceWalkEstimates
open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem pair_le_diagonal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    a * b + a * b ≤ a * a + b * b := by
  have hab := ENNReal.mul_ne_top ha hb
  have haa := ENNReal.mul_ne_top ha ha
  have hbb := ENNReal.mul_ne_top hb hb
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hab,hab⟩)
    (ENNReal.add_ne_top.mpr ⟨haa,hbb⟩)).mp
  rw [ENNReal.toReal_add hab hab, ENNReal.toReal_add haa hbb]
  simp only [ENNReal.toReal_mul]
  nlinarith [sq_nonneg (a.toReal-b.toReal)]

theorem referenceWalkCollisionProbabilityFromSites_identities_and_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (x y : LatticeSite d) (k : ℕ),
  let q := referenceWalkCollisionProbabilityFromSites p
  q x y k = referenceWalkTransitionProbability (differenceStepDistribution p)
    0 k (Nat.zero_le k) 0 (y - x) ∧
  ((∀ z, p (-z) = p z) →
    q x y k = referenceWalkTransitionProbability p 0 (2 * k) (Nat.zero_le _) x y) ∧
  q x y k ≤ referenceWalkCollisionProbability p k ∧
  q x x k = referenceWalkCollisionProbability p k ∧
  referenceWalkCollisionGreenFunctionFromSites p x x = referenceWalkCollisionGreenFunction p ∧
  (∀ a b : PathIncrements d k, pathCollisionLocalTimeFromSites x x a b =
    pathCollisionLocalTime k a b)
) :=
by
  intro d p x y k q
  let K := ConvolutionKernel.ofFunction p
  have diag (z : LatticeSite d) (n : ℕ) :
      q z z n = referenceWalkCollisionProbability p n := by
    rw [collision_eq_endpointProbability_square_sum]
    simp only [q, referenceWalkCollisionProbabilityFromSites,
      transition_eq_endpointProbability, Nat.sub_zero, ← pow_two]
    exact (Equiv.subRight z).tsum_eq (fun r => (endpointProbability p n r)^2)
  have diff : q x y k = referenceWalkTransitionProbability (differenceStepDistribution p)
      0 k (Nat.zero_le k) 0 (y - x) := by
    simp only [q, referenceWalkCollisionProbabilityFromSites, transition_eq_endpointProbability,
      Nat.sub_zero, sub_zero, endpointProbability_eq_coeff_pow, differenceKernel_eq_mul_reflect,
      mul_pow, ← ConvolutionKernel.reflect_pow, ConvolutionKernel.coeff_mul,
      ConvolutionKernel.coeff_reflect]
    refine Eq.trans ?_ ((Equiv.subRight x).tsum_eq
      (fun z => (K ^ k).coeff z * (K ^ k).coeff (-(y - x - z))))
    apply tsum_congr
    intro z
    change _ = (K ^ k).coeff (z - x) * (K ^ k).coeff (-(y - x - (z - x)))
    rw [show -(y - x - (z - x)) = z - y by abel]
  refine ⟨diff, ?_, ?_, diag x k, ?_, ?_⟩
  · intro hs
    rw [diff]
    simp only [transition_eq_endpointProbability, Nat.sub_zero, sub_zero,
      endpointProbability_eq_coeff_pow]
    have hr : ConvolutionKernel.reflect K = K := by
      ext z
      simp only [K, ConvolutionKernel.coeff_reflect, ConvolutionKernel.coeff_ofFunction, hs]
    rw [differenceKernel_eq_mul_reflect, show ConvolutionKernel.reflect
      (ConvolutionKernel.ofFunction p) = K from hr]
    change ((K * K)^k).coeff _ = (K^(2*k)).coeff _
    rw [← pow_two, ← pow_mul]
  · apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
    rw [two_mul, two_mul, ← diag x k]
    have hd := (diag x k).trans (diag y k).symm
    conv_rhs => rhs; rw [hd]
    simp only [q, referenceWalkCollisionProbabilityFromSites, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro z
    apply pair_le_diagonal
    all_goals
      rw [transition_eq_endpointProbability]
      exact ne_of_lt (lt_of_le_of_lt (endpointProbability_le_one _ _ _) ENNReal.one_lt_top)
  · exact tsum_congr fun j => diag x (j : ℕ)
  · intro a b
    unfold pathCollisionLocalTimeFromSites pathCollisionLocalTime
    apply Fintype.sum_equiv (finCongr (min_self k))
    intro j
    simp only [pathPosition, add_right_inj]
    rfl

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
