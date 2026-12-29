module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.TiltedMoment
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.LogMoment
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

theorem expected_full_path_overlap_le_of_log_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (N : ℕ+) (a : ℝ) (ha : 0 < a),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R : Ω → ℝ := fun η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let Ba := ((1 - χa * G)⁻¹).toReal
  χa * G < 1 →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧
  (Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν →
    Integrable (fun η => Real.log (W N η).toReal) P) ∧
  (Integrable (fun η => Real.log (W N η).toReal) P →
    a * (N : ℝ) * (∫ η, R η ∂P) ≤
      Real.log Ba - 2 * (∫ η, Real.log (W N η).toReal ∂P))
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl x N a ha W w R χ G χa Ba hs
  obtain ⟨h, hR, hv, hvb, hj⟩ := tiltEstimate p ν β he P ω hi hl x N a ha hs
  refine ⟨h, hR, fun habs => (logFinite p ν β he habs P ω hl hi).2 x N, ?_⟩
  intro hlog
  let F (η : Ω) := 2 * Real.log (W N η).toReal + a * (N : ℝ) * R η
  have hF : Integrable F P := (hlog.const_mul 2).add (hR.const_mul _)
  have hle : (∫ η, Real.exp (F η) ∂P) ≤ Ba := by
    apply le_trans _ hvb
    have point (η : Ω) (hη : 0 < W N η ∧ W N η < ⊤) :
        Real.exp (F η) = (W N η).toReal ^ 2 * Real.exp (a * (N : ℝ) * R η) := by
      unfold F
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log
        (ENNReal.toReal_pos hη.1.ne' hη.2.ne), pow_two]
    refine integral_mono_ae (hv.mono' hF.aemeasurable.exp.aestronglyMeasurable ?_) hv ?_
    · filter_upwards [h, hj] with η hη j
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, point η ⟨hη.1,hη.2.1⟩]
      exact mul_le_mul_of_nonneg_left j.1 (sq_nonneg _)
    · filter_upwards [h, hj] with η hη j
      rw [point η ⟨hη.1,hη.2.1⟩]
      exact mul_le_mul_of_nonneg_left j.1 (sq_nonneg _)
  have hiF : Integrable (fun η => Real.exp (F η)) P := by
    refine hv.mono' hF.aemeasurable.exp.aestronglyMeasurable ?_
    filter_upwards [h,hj] with η hη j
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold F
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log
      (ENNReal.toReal_pos hη.1.ne' hη.2.1.ne), ← pow_two]
    exact mul_le_mul_of_nonneg_left j.1 (sq_nonneg _)
  have hJ := (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hF hiF).trans hle
  have hlog' := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hJ)).mpr hJ
  unfold F at hlog'
  rw [integral_add (hlog.const_mul _) (hR.const_mul _), integral_const_mul, integral_const_mul] at hlog'
  linarith only [hlog']

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
