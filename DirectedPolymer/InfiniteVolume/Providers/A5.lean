module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA5

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (ξ : ℕ+ × LatticeSite d → ℝ)
  (m n N : ℕ) (hmn : m ≤ n) (hnN : n ≤ N) (x : LatticeSite d)
  (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) m N (hmn.trans hnN) x ≠ ∞)
  (a : PathIncrements d (n - m)),
  polymerPrefixProbability p (gibbsFactor β ξ) m n N hmn hnN x hf a =
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ξ) m n hmn x a *
      normalizedPointToPlanePartitionFunction p ν β hExp ξ n N hnN
        (pathPosition m n x a ⟨n, hmn, le_rfl⟩) /
      normalizedPointToPlanePartitionFunction p ν β hExp ξ m N (hmn.trans hnN) x
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A5

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
