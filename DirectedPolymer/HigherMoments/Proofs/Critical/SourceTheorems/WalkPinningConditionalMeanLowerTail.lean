/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningConditionalMeanLowerTail.
Original source fingerprint: 714d8897983a43ce8ff4a4f56b928e985b7ff4c83bb8260a08efd79078058a06.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningConditionalMeanLowerTail
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.BlockQuadraticForm
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TiltedExpectation
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ConditionalRenewalExpectation

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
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
              then 1 else 0) ≤ ζ :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_conditional_mean_lower_tail ε ζ hε hζ

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
