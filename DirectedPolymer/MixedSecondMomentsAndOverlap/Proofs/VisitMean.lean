module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A4
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.OverlapPair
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

theorem walkVisit {d : ℕ+} (p : PMF (LatticeSite d)) (x y : LatticeSite d)
    (k N : ℕ) (hk : k ≤ N) :
    (∑' s : PathIncrements d N,
      if pathPosition 0 N x s ⟨k,Nat.zero_le _,hk⟩ = y then referencePathProbability p s else 0) =
      referenceWalkTransitionProbability p 0 k (Nat.zero_le _) x y := by
  simp only [referenceWalkTransitionProbability, pathPosition_eq_incrementPrefixSum, Nat.sub_zero]
  rw [← Nat.add_sub_of_le hk, tsum_increment_append k (N-k)]
  apply tsum_congr
  intro a
  simp_rw [incrementPrefixSum_append_left _ _ le_rfl, referencePathProbability_append]
  split_ifs
  · rw [ENNReal.tsum_mul_left, referencePathProbability_total, mul_one]
  · simp

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

include hi hl in
theorem weightedVisit (x y : LatticeSite d) (N : ℕ) (k : Set.Icc 0 N) :
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le _) x
    let V : Ω → ℝ≥0∞ := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        PMF.map (fun s => pathPosition 0 N x s k)
          (polymerMeasure p (w η) 0 N (Nat.zero_le _) x hf) y
      else 0
    AEMeasurable V P ∧ (∫⁻ η, W η * V η ∂P) =
      referenceWalkTransitionProbability p 0 k.val (Nat.zero_le _) x y := by
  intro w W V
  obtain ⟨hm, _, hf⟩ := weightFacts p ν β hExp P ω hi hl 0 N (Nat.zero_le _) x
  obtain ⟨v, hv, hvi, hvl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let T (s : PathIncrements d N) (η : Ω) := if pathPosition 0 N x s k = y then
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp (fun j => v j η))
      0 N (Nat.zero_le _) x s else 0
  have ht (s) : Measurable (T s) := by
    unfold T
    split_ifs
    · exact measurable_const.mul (normalized_pathWeight_measurable ν β hExp v 0 N (Nat.zero_le _)
        (fun j _ _ => hv j) x s)
    · exact measurable_const
  have eq : (fun η => W η * V η) =ᵐ[P] fun η => ∑' s, T s η := by
    filter_upwards [hf, he] with η h e
    unfold V
    rw [dite_eq_left h.2.2, PMF.map_apply, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro s
    unfold T
    by_cases hs : pathPosition 0 N x s k = y
    · rw [ite_eq_left hs, ite_eq_left hs.symm]
      unfold W w
      rw [weightTimesProbability, show (fun j => ω j η) = (fun j => v j η) from funext e]
    · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs), mul_zero]
  constructor
  · have hs : Measurable (fun η => ∑' s, T s η) := Measurable.tsum ht
    refine (hm.inv.mul hs.aemeasurable).congr ?_
    filter_upwards [hf, eq] with η h e
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← e]
    exact ENNReal.inv_mul_cancel_left h.1.ne' h.2.1.ne
  · rw [lintegral_congr_ae eq, lintegral_tsum (fun s => (ht s).aemeasurable),
      ← walkVisit p x y k.val N k.property.2]
    apply tsum_congr
    intro s
    unfold T
    split_ifs
    · unfold unnormalizedPolymerWeight
      rw [lintegral_const_mul _
        (normalized_pathWeight_measurable ν β hExp v 0 N (Nat.zero_le _) (fun j _ _ => hv j) x s),
        normalized_pathWeight_lintegral ν β hExp P v hv hvi hvl, mul_one]
    · exact lintegral_zero

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
