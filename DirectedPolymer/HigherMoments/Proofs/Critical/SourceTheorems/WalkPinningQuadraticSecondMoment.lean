/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningQuadraticSecondMoment.
Original source fingerprint: 89aac8c3caa444288cace3ccc0a214c946903f599190e2905d30afbb71d0d5f0.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.BlockQuadraticForm
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningQuadraticSecondMoment

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem uniform_walk_pinning_block_quadratic_second_moment : (
∀ (d : ℕ) (hd : 0 < d),
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+,
    (∑ s : WalkSteps d (L : ℕ),
      (walkPinningBlockQuadraticForm hd L s 1 (by simp)) ^ (2 : ℕ)) /
      (2 * (d : ℝ)) ^ (L : ℕ) ≤ C
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.uniform_walk_pinning_block_quadratic_second_moment

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
