module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.VisitSquare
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

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem expected_full_path_overlap_ge_of_finite_second_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R : Ω → ℝ := fun η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b := ∫ η, (W N η).toReal ^ 2 ∂P
  let GN := ∑ k ∈ Finset.Icc 1 (N : ℕ), (referenceWalkCollisionProbability p k).toReal
  χ < ⊤ →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧ Integrable (fun η => (W N η).toReal ^ 2) P ∧ 0 < b ∧
  GN / ((N : ℝ) * b) ≤ ∫ η, R η ∂P
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl x N W w R χ b GN hc
  have hf := weightFacts p ν β he P ω hi hl 0 N (Nat.zero_le _) x
  have hr : Integrable R P := fullIntegrable p ν β P ω hl x N
  have hN : 0 < (N:ℝ) := by exact_mod_cast N.property
  have hx : MemLp (fun η => (W N η).toReal) 2 P ∧ (∫ η, (W N η).toReal ∂P) = 1 := by
    simpa only [zero_add, W] using realWeight p ν β he P ω hi hl 0 x hc N
  have hi2 := hx.1.integrable_sq
  have hb : 0 < b := by
    have hg := ((hx.1.integrable (by norm_num)).const_mul 2).sub (integrable_const (1:ℝ))
    have h := integral_mono hg hi2 (fun η => show 2 * (W N η).toReal - 1 ≤ (W N η).toReal ^ 2
      from by nlinarith [sq_nonneg ((W N η).toReal - 1)])
    simp only [Pi.sub_apply, integral_sub ((hx.1.integrable (by norm_num)).const_mul 2)
      (integrable_const (1:ℝ)), integral_const_mul, hx.2, integral_const, probReal_univ,
      one_smul] at h
    exact lt_of_lt_of_le (by norm_num) h
  refine ⟨hf.2.2, hr, hi2, hb, ?_⟩
  have hR0 : 0 ≤ ∫ η, R η ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [hf.2.2] with η h
    unfold R
    rw [dite_eq_left h.2.2]
    exact (conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η) 0 N
      (Nat.zero_le _) x h.2.2 1 N (Nat.zero_le _) N.property le_rfl).2.1
  have hbe : (∫⁻ η, W N η ^ 2 ∂P) = ENNReal.ofReal b := by
    unfold b
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hf.2.2] with η h
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.2.1.ne]
  have htot : (∑ k ∈ Finset.Icc 1 (N:ℕ), referenceWalkCollisionProbability p k) ≤
      (∫⁻ η, W N η ^ 2 ∂P) * ENNReal.ofReal ((N:ℝ) * ∫ η, R η ∂P) :=
    totalVisit p ν β he P ω hi hl x N
  rw [hbe] at htot
  have heq := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) htot
  rw [ENNReal.toReal_sum (fun i _ => ((collisionProbability_le_one p i).trans_lt
    ENNReal.one_lt_top).ne), ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (mul_nonneg hN.le hR0)] at heq
  rw [div_le_iff₀ (mul_pos hN hb)]
  exact heq.trans_eq (by ring)

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
