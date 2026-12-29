/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.WalkPinningConditionalMeanLowerTail.
Original source fingerprint: 59e163b87f19229bcabf3b8aec125f3cfda75cc4a80e52b385facbac5b7cad6a.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConditionalMean.MeanLowerTail

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
public section

theorem walk_pinning_conditional_mean_lower_tail (ε ζ : ℝ) (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ u : ℝ, 0 < u ∧ ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
      ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b, 1 ≤ a.val →
        ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        let F : WalkSteps 3 L.val → ℝ :=
          fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA =>
            if walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F ≤
                u * Real.sqrt (Real.log (L.val : ℝ))
              then 1 else 0) ≤ ζ := by
  exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean.conditional_mean_lower_tail ε ζ hε hζ

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
