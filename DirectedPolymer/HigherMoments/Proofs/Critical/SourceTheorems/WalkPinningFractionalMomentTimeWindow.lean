/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningFractionalMomentTimeWindow.
Original source fingerprint: 411173fee474f072541e0539a0387d86f72de8be0bb7bc40eeea8182c2947a18.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningFractionalMomentTimeWindow
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalConstrainedPartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

open scoped BigOperators Classical
open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_renewal_constrained_fractional_moments_time_window_decay :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
      ∀ (ε γ : ℝ),
        0 < ε → ε < 1 / 2 →
        0 < γ → γ < 1 →
        1 - ε < 2 * γ - 1 →
        2 - 2 * γ < γ * (1 / 2 - ε) →
        ∀ η : ℝ, 0 < η →
          ∀ᶠ L : ℕ+ in atTop,
            ∀ N : ℕ,
              Real.rpow (L : ℝ) (1 - ε) ≤ (N : ℝ) →
              N ≤ (L : ℕ) →
              Real.rpow (L : ℝ) (2 - 2 * γ) *
                ((∑ s : WalkSteps d N,
                    Real.rpow
                      (walkPinningRenewalConstrainedPartitionFunction hd
                        (Nat.le_trans (Nat.le_succ 3) hd4)
                        (1 + (L : ℝ)⁻¹) s) γ) /
                  (2 * (d : ℝ)) ^ N) < η :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_renewal_constrained_fractional_moments_time_window_decay

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
