/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltRenewalComparison.
Original source fingerprint: 4f446527742a54448b03ce7a50ee79013e65d4ff4f17d24753fd4d808b85442e.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningTwoStepTiltRenewalComparison
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltRenewalKernel
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltExpectation
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalConstrainedPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalCountLaplaceTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Classical ENNReal
open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_two_step_tilt_renewal_comparison :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
    ∃ (K : PMF ℕ+) (b : ℝ), 0 < b ∧
      Tendsto
        (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) ((d : ℝ) / 2))
        atTop (nhds b) ∧
      ∃ c : ℝ, 0 < c ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
            t < δ →
              (∀ (i : ℕ) (n : ℕ+),
                (∑' r : ℕ+, if n ≤ r then
                  walkPinningTwoStepTiltRenewalKernel hd
                    (Nat.le_trans (Nat.le_succ 3) hd4) t ht.le htd
                    i (i + (r : ℕ)) (Nat.lt_add_of_pos_right r.pos)
                  else 0) ≤
                ∑' r : ℕ+, if n ≤ r then (K r).toReal else 0) ∧
              ∀ (N : ℕ), 0 < N →
                walkPinningTwoStepTiltExpectation hd t ht.le htd
                  (fun s : WalkSteps d N =>
                    walkPinningRenewalConstrainedPartitionFunction hd
                      (Nat.le_trans (Nat.le_succ 3) hd4) (1 + t ^ 2) s) ≤
                  renewalCountLaplaceTransform K (c * t) N :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_two_step_tilt_renewal_comparison
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
