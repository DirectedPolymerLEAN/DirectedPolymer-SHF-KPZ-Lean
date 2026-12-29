module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.VisitMean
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
open GibbsOverlap

theorem csPair {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X V : Ω → ℝ≥0∞)
    (hx : AEMeasurable X P) (hv : AEMeasurable V P) :
    (∫⁻ η, X η * V η ∂P)^2 ≤ (∫⁻ η, X η ^ 2 ∂P) * ∫⁻ η, V η ^ 2 ∂P := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hx hv
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  refine (ENNReal.pow_le_pow_left (n := 2) h).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num

theorem pmfSquare {α : Type*} (q : PMF α) :
    ENNReal.ofReal (∑' y, (q y).toReal ^ 2) = ∑' y, q y ^ 2 := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun y => sq_nonneg _) (pmf_square_summable q)]
  simp only [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top _)]

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

include hi hl in
theorem totalVisit (x : LatticeSite d) (N : ℕ+) :
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le _) x
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R : Ω → ℝ := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    (∑ k ∈ Finset.Icc 1 (N:ℕ), referenceWalkCollisionProbability p k) ≤
      (∫⁻ η, W η ^ 2 ∂P) * ENNReal.ofReal ((N:ℝ) * ∫ η, R η ∂P) := by
  intro W w R
  let S := Finset.Icc 1 (N:ℕ)
  let k (i : S) : Set.Icc 0 (N:ℕ) := ⟨i.val, Nat.zero_le _, (Finset.mem_Icc.mp i.property).2⟩
  let V (i : S) (y : LatticeSite d) (η : Ω) :=
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      PMF.map (fun s => pathPosition 0 N x s (k i))
        (polymerMeasure p (w η) 0 N (Nat.zero_le _) x hf) y
    else 0
  have hV (i : S) (y : LatticeSite d) : AEMeasurable (V i y) P :=
    (weightedVisit p ν β hExp P ω hi hl x y N (k i)).1
  have hW := weightFacts p ν β hExp P ω hi hl 0 N (Nat.zero_le _) x
  have hN : 0 < (N:ℝ) := by exact_mod_cast N.property
  have hR : Integrable R P := fullIntegrable p ν β P ω hl x N
  have hr0 : ∀ᵐ η ∂P, 0 ≤ (N:ℝ) * R η := by
    filter_upwards [hW.2.2] with η h
    unfold R
    rw [dite_eq_left h.2.2]
    exact mul_nonneg hN.le
      (conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η) 0 N (Nat.zero_le _) x
        h.2.2 1 N (Nat.zero_le _) N.property le_rfl).2.1
  have hsum : ENNReal.ofReal ((N:ℝ) * ∫ η, R η ∂P) =
      ∑ i : S, ∑' y, ∫⁻ η, (V i y η)^2 ∂P := by
    have hV2 (i : S) (y : LatticeSite d) : AEMeasurable (fun η => (V i y η)^2) P :=
      (hV i y).pow_const 2
    have hm (i : S) : AEMeasurable (fun η => ∑' y, (V i y η)^2) P :=
      AEMeasurable.tsum (hV2 i)
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hR.const_mul _) hr0]
    simp_rw [← lintegral_tsum (hV2 _)]
    rw [← lintegral_finsetSum' _ (fun i _ => hm i)]
    refine lintegral_congr_ae ?_
    filter_upwards [hW.2.2] with η h
    unfold R
    rw [dite_eq_left h.2.2]
    unfold expectedIntervalOverlap
    rw [Nat.card_Icc, Nat.add_sub_cancel,
      mul_div_cancel₀ _ hN.ne', ENNReal.ofReal_sum_of_nonneg (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    have hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ := h.2.2
    simp only [V, dite_eq_left hf]
    exact pmfSquare (PMF.map (fun s => pathPosition 0 N x s (k i))
      (polymerMeasure p (w η) 0 N (Nat.zero_le _) x h.2.2))
  rw [hsum, Finset.mul_sum, ← Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro i _
  rw [← (referenceWalkCollisionProbabilityFromSites_identities_and_bound p x x i.val).2.2.2.1,
    referenceWalkCollisionProbabilityFromSites, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro y
  have he : (∫⁻ η, W η * V i y η ∂P) =
      referenceWalkTransitionProbability p 0 i.val (Nat.zero_le _) x y :=
    (weightedVisit p ν β hExp P ω hi hl x y N (k i)).2
  rw [← he, ← pow_two]
  exact csPair P W (V i y) hW.1 (hV i y)

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
