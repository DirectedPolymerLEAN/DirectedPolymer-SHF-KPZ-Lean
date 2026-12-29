-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

import DirectedPolymer.FullPathOverlapSecondMomentRegime.Providers.C3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
public section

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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Providers.exists_two_sided_expected_full_path_overlap_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
