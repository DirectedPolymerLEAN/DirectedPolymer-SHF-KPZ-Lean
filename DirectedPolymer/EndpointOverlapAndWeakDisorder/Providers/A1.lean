module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA1
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers
@[expose] public section


theorem predictiveEndpointOverlap_comparison_with_endpointOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞),
  let q := ∑' z : LatticeSite d, (p z).toReal ^ 2
  let R := expectedIntervalOverlap p w m n hmn x h n n hmn le_rfl le_rfl
  let I := predictiveEndpointOverlap p w m (n + 1) (Nat.lt_succ_of_le hmn) x h
  0 < q ∧ q * R ≤ I ∧ I ≤ R
) := by
  exact DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.predictiveEndpointOverlap_comparison_with_endpointOverlap

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers
