module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.C1
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B4
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs DirectedPolymer.Internal.ReferenceWalkEstimates

theorem firstCollision {d : ℕ+} (p : PMF (LatticeSite d)) :
    0 < (referenceWalkCollisionProbability p 1).toReal := by
  obtain ⟨z,hz⟩ := p.support_nonempty
  have hp : 0 < p z := (p.apply_pos_iff z).2 hz
  refine ENNReal.toReal_pos ?_ ((collisionProbability_le_one p 1).trans_lt ENNReal.one_lt_top).ne
  apply ne_of_gt
  rw [collision_eq_endpointProbability_square_sum]
  apply lt_of_lt_of_le (ENNReal.pow_pos hp 2)
  simpa only [endpointProbability_one] using
    (ENNReal.le_tsum z (f := fun z => (endpointProbability p 1 z)^2))

set_option maxHeartbeats 950000 in

theorem expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun z : ℝ => Real.exp (β * z)) ν)
  (hLog : Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let H := ∫ z, max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val) ∂ν
  let B := ((1 - χ * G)⁻¹).toReal
  let C₀ := (1 + 16 * H) * (1 + χ.toReal)
  G < ⊤ → χ * G < 1 →
  ∀ a : ℝ, 0 < a →
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let Ba := ((1 - χa * G)⁻¹).toReal
  χa * G < 1 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (N : ℕ+),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R : Ω → ℝ := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
    Integrable R P ∧
    0 < (referenceWalkCollisionProbability p 1).toReal ∧
    (referenceWalkCollisionProbability p 1).toReal / (B * (N : ℝ)) ≤ (∫ η, R η ∂P) ∧
    (∫ η, R η ∂P) ≤ (Real.log Ba + 32 * C₀ * G.toReal * B ^ 2) / (a * (N : ℝ))
) :=
by
  intro d p ν _ β he hlg χ G H B C hf hs a ha χa Ba ht Ω _ P _ ω hi hl x N w R
  have hC := neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one
    p ν β he hlg hf hs P ω hi hl 0 N (Nat.zero_le _) x
  have hlower := expected_full_path_overlap_ge_of_finite_second_moment
    p ν β he P ω hi hl x N (finiteTilt hs)
  have hu := (expected_full_path_overlap_le_of_log_moment p ν β he P ω hi hl x N a ha ht).2.2.2 hC.2.1
  have hN : 0 < (N:ℝ) := by exact_mod_cast N.property
  have hbet := (uniformSecond p ν β he P ω hi hl hs x N).2.2
  obtain ⟨hfin,hR,_,hb,hlow⟩ := hlower
  refine ⟨hfin.mono (fun _ h => h.2.2),hR,firstCollision p,?_,?_⟩
  · apply le_trans _ hlow
    rw [mul_comm B]
    refine div_le_div₀ (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ?_
      (mul_pos hN hb) (mul_le_mul_of_nonneg_left hbet hN.le)
    exact Finset.single_le_sum (f := fun k => (referenceWalkCollisionProbability p k).toReal)
      (fun i _ => ENNReal.toReal_nonneg) (Finset.mem_Icc.mpr ⟨le_rfl, N.property⟩)
  · let W := fun η => normalizedPointToPlanePartitionFunction p ν β he (fun j => ω j η)
      0 N (Nat.zero_le _) x
    have hd : -(∫ η, Real.log (W η).toReal ∂P) ≤ 16*C*G.toReal*B^2 := hC.2.2.2
    change a * (N:ℝ) * (∫ η, R η ∂P) ≤ Real.log Ba - 2 * (∫ η, Real.log (W η).toReal ∂P) at hu
    rw [le_div_iff₀ (mul_pos ha hN)]
    linarith only [hu,hd]

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
