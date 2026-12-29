module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.C2
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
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

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem exists_two_sided_expected_full_path_overlap_bounds : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun z : ℝ => Real.exp (β * z)) ν)
  (hLog : Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  G < ⊤ → χ * G < 1 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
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
    c / (N : ℝ) ≤ (∫ η, R η ∂P) ∧ (∫ η, R η ∂P) ≤ C / (N : ℝ)
) :=
by
  intro d p ν _ β he hlg χ G hf hs
  obtain ⟨a,ha,ht⟩ := (exists_positive_collision_tilt_iff χ G).mpr ⟨hf,hs⟩
  let B := ((1-χ*G)⁻¹).toReal
  let χa := (1+χ) * ENNReal.ofReal (Real.exp a) - 1
  let Ba := ((1-χa*G)⁻¹).toReal
  let H := ∫ r, max 0 (-Real.log (normalizedDisorderWeight ν β he r).val) ∂ν
  let C := (1 + 16 * H) * (1 + χ.toReal)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (scalarBound hs).1
  have hBa : 0 ≤ Real.log Ba := Real.log_nonneg (scalarBound ht).1
  have hG : 0 < G.toReal := ENNReal.toReal_pos (collisionGreen_pos p).ne' hf.ne
  have hH : 0 ≤ H := integral_nonneg fun _ => le_max_left _ _
  have hC : 0 < C := by unfold C; positivity
  let q := (referenceWalkCollisionProbability p 1).toReal
  refine ⟨q / B, (Real.log Ba + 32*C*G.toReal*B^2) / a,
    div_pos (firstCollision p) hB, div_pos (add_pos_of_nonneg_of_pos hBa (by positivity)) ha, ?_⟩
  intro Ω _ P _ ω hi hl x N w R
  obtain ⟨hF,hR,_,hlo,hup⟩ := expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one
    p ν β he hlg hf hs a ha ht P ω hi hl x N
  refine ⟨hF,hR,?_,?_⟩
  · rw [div_div]
    exact hlo
  · rw [div_div]
    exact hup

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
