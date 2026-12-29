module
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
import Mathlib.Tactic
public import DirectedPolymer.StrongDisorderGap.TruncatedCollisionGreenFunction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n₀ : ℕ) (x y : LatticeSite d),
  let G := truncatedCollisionGreenFunction p
  G n₀ x y = G n₀ y x ∧ (∑' z : LatticeSite d, G n₀ x z) = (n₀ : ℝ≥0∞) ∧
  G n₀ x x = G n₀ 0 0 ∧
  (⨆ k : ℕ, G k x y) = referenceWalkCollisionGreenFunctionFromSites p x y ∧
  (⨆ k : ℕ, G k x x) = referenceWalkCollisionGreenFunction p
) := by
  intro d p n₀ x y G
  let q := referenceWalkCollisionProbabilityFromSites p
  have mass (k : ℕ) : (∑' z, q x z k) = 1 := by
    -- The meeting event uses the difference walk even for a nonsymmetric law.
    simp_rw [q, fun z => (referenceWalkCollisionProbabilityFromSites_identities_and_bound p x z k).1,
      transition_eq_endpointProbability, sub_zero]
    exact ((Equiv.subRight x).tsum_eq (endpointProbability (differenceStepDistribution p)
      (k - 0))).trans (endpointProbability_total _ _)
  have limit (z : LatticeSite d) : (⨆ k, G k x z) =
      referenceWalkCollisionGreenFunctionFromSites p x z := by
    unfold referenceWalkCollisionGreenFunctionFromSites
    rw [← Equiv.pnatEquivNat.symm.tsum_eq, ENNReal.tsum_eq_iSup_nat]
    rfl
  refine ⟨?_, ?_, ?_, limit y, (limit x).trans
    (referenceWalkCollisionProbabilityFromSites_identities_and_bound p x x 0).2.2.2.2.1⟩
  · refine Finset.sum_congr rfl fun j _ => tsum_congr fun z => mul_comm _ _
  · change (∑' z, ∑ j ∈ Finset.range n₀, q x z (j+1)) = _
    rw [Summable.tsum_finsetSum (f := fun j z => q x z (j+1))
      (fun _ _ => ENNReal.summable)]
    simp only [mass, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact (referenceWalkCollisionProbabilityFromSites_identities_and_bound
      p x x (j+1)).2.2.2.1.trans
      (referenceWalkCollisionProbabilityFromSites_identities_and_bound
        p 0 0 (j+1)).2.2.2.1.symm

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
