/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningConditionalVarianceBound.
Original source fingerprint: 17e5583b596ce8f3aa9a40085b296cb8139c2dfe85e7e1ad0c5c0b3ea8334099.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningConditionalVarianceBound
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.BlockQuadraticForm
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TiltedExpectation
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ConditionalRenewalExpectation

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_conditional_variance_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+, 1 < L.val →
      ∀ a b : Fin (L.val + 1), ∀ hab : a ≤ b, 1 ≤ a.val →
        ε * (L.val : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) →
        let F : WalkSteps 3 L.val → ℝ :=
          fun s => walkPinningBlockQuadraticForm (by decide : 0 < 3) L s 1 (by simp)
        walkPinningConditionalRenewalExpectation (by decide : 0 < 3) (by decide : 3 ≤ 3)
          a b hab (fun A hA =>
            walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
              (fun s => (F s - walkPinningTiltedExpectation (by decide : 0 < 3) a A hA F) ^ 2)) ≤
          C * Real.rpow (Real.log (L.val : ℝ)) ((3 : ℝ) / 4) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_conditional_variance_bound

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
