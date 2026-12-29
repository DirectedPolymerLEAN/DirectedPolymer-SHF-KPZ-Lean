-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Endpoint overlap and weak disorder. Approved 17 December 2026, A1. -/
module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.A1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers.predictiveEndpointOverlap_comparison_with_endpointOverlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
