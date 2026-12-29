/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningThreeDimensionalChangeMeasureEstimate.
Original source fingerprint: b0f5917c692110e86f9f0ab283b09c2350906ab22679f3e37973ef3b8c92aeb2.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ChangeWeight
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.CoarsePartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalBlockProbability
public import Mathlib.Data.PNat.Interval
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningThreeDimensionalChangeMeasureEstimate

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_three_dimensional_change_measure_estimate : (
∀ (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (η : ℝ), 0 < η →
  ∃ L0 : ℕ+, ∀ L : ℕ+, L0 ≤ L →
    ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ+) (I : Finset ℕ+) (hI : I ⊆ Finset.Icc (1 : ℕ+) m),
        m ∈ I →
          (∑ s : WalkSteps 3 (m.val * L.val),
            walkPinningChangeWeight (d := 3) (by decide) L K γ hγ hγ1 s I
              (fun k hk => Nat.mul_le_mul_right L.val
                (show k.val ≤ m.val from (Finset.mem_Icc.mp (hI hk)).2)) *
            walkPinningCoarsePartitionFunction (d := 3) (by decide) (by decide)
              (1 + (L.val : ℝ)⁻¹) L s I) /
            (2 * (3 : ℝ)) ^ (m.val * L.val) ≤
          η ^ I.card *
            walkPinningRenewalBlockProbability (d := 3) (by decide) (by decide)
              (m.val * L.val) L I
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_three_dimensional_change_measure_estimate

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
