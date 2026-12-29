/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ConstrainedSummability.EndpointCriterion.
Original source fingerprint: d72e0838e286e7a744ae9fb80642fac6c572d64ba11eb8ebb9b811cca63e5e4c.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConstrainedSummability.HomogeneousChains
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningCoarseGraining

/-! The finite chain majorant gives summability at every positive block endpoint.
This helper does not supply its actual-model chain bound. -/

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
public section

theorem block_renewal_moments_summable_of_chain_bound
    (L : ℕ+) (z γ C : ℝ) (hz : 0 ≤ z) (q : ℕ → ℝ)
    (hq : ∀ n, 0 ≤ q n) (hq0 : q 0 = 0)
    (hqs : Summable q) (hqm : (∑' n, q n) < 1)
    (hbound : ∀ m : ℕ+,
      (∑ s : WalkSteps 3 (m.val * L.val),
        (walkPinningRenewalConstrainedPartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
          z s) ^ γ) / (6 : ℝ) ^ (m.val * L.val) ≤
        C * finiteConstrainedChainSum (fun i j => q (j - i)) m.val) :
    Summable (fun n : ℕ =>
      (∑ s : WalkSteps 3 ((n + 1) * L.val),
        (walkPinningRenewalConstrainedPartitionFunction (by decide : 0 < 3) (by decide : 3 ≤ 3)
          z s) ^ γ) / (6 : ℝ) ^ ((n + 1) * L.val)) := by
  have hs := ((summable_nat_add_iff 1).mpr (homogeneous_chain_sum_summable q hq hq0 hqs hqm)).mul_left C
  apply hs.of_nonneg_of_le
  · intro n
    apply div_nonneg _ (pow_nonneg (by norm_num) _)
    exact Finset.sum_nonneg (fun s _ => Real.rpow_nonneg
      (walkPinningRenewalConstrainedPartitionFunction_nonneg (by decide : 0 < 3)
        (by decide : 3 ≤ 3) hz s) γ)
  · intro n
    convert hbound ⟨n + 1, Nat.succ_pos n⟩ using 1 <;> simp
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_univ]
      exact iff_of_true trivial (Finset.mem_univ _)
    · intro s _
      rfl

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
