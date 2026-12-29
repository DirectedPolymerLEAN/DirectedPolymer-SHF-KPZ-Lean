/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltRenewalAnnealedIdentity.
Original source fingerprint: 76c39cf19e235a48881ac4ce7ee4dc3235ebcd8459f3c50f0ca24db75fc61529.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningTwoStepTiltRenewalAnnealedIdentity
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltRenewalKernel
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningCoarseGraining

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_two_step_tilt_renewal_annealed_identity :
    ∀ {d : ℕ}
    (hd : 0 < d) (hd4 : 4 ≤ d)
    (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹)
    (z : ℝ) (hz : 1 < z) (N : ℕ) (hN : 0 < N),
    walkPinningTwoStepTiltExpectation hd t ht.le htd
      (fun s : WalkSteps d N =>
        walkPinningRenewalConstrainedPartitionFunction hd (Nat.le_trans (Nat.le_succ 3) hd4) z s) =
      ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
        if A.sup (fun k => k.val) = N then
          ∏ k ∈ A,
            (z / (walkCollisionGreenFunction hd).toReal) *
              (if Even (walkPinningPreviousMarkedTime A k).val then
                (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal
              else
                (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal) *
              walkPinningTwoStepTiltRenewalKernel hd (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd
                (walkPinningPreviousMarkedTime A k).val k.val
                (Auxiliary.walkPinningPreviousMarkedTime_lt A k)
        else 0 :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_two_step_tilt_renewal_annealed_identity

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
