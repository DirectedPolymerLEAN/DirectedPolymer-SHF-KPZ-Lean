/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningThreeDimensionalRenewalBlockSpacingBound.
Original source fingerprint: 941fd7b114eda34da74b4a31c0a09430afa98b60c9fdb75557554d9b55b741db.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalBlockProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Interval
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningThreeDimensionalRenewalBlockSpacingBound

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_three_dimensional_renewal_block_spacing_bound : (
∃ C2 : ℝ, 0 < C2 ∧ ∃ L0 : ℕ+,
  ∀ L : ℕ+, L0 ≤ L → ∃ C1 : ℝ, 0 < C1 ∧
    ∀ (m : ℕ+) (I : Finset ℕ+), I ⊆ Finset.Icc (1 : ℕ+) m →
      walkPinningRenewalBlockProbability (d := 3) (by decide) (by decide)
        (m.val * L.val) L I ≤
        C1 * C2 ^ I.card *
          ∏ j ∈ I,
            Real.rpow
              (((j.val - (I.filter (fun i => i < j)).sup (fun i => i.val) : ℕ) : ℝ))
              (-(7 / 5 : ℝ))
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_three_dimensional_renewal_block_spacing_bound

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
