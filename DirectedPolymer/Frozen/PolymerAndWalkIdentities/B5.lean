-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.LocalizationAndBridges
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
import DirectedPolymer.PolymerAndWalkIdentities.Providers.B5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem backwardPolymerTransitionProbability_one_step : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s : ℕ) (hms : m ≤ s) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z)
    (hf : pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z ≠ ∞)
    (y : LatticeSite d),
  backwardPolymerTransitionProbability p w m s (s+1) hms (Nat.le_succ s) x z hp hf y =
    pointToPointPartitionFunction p w m s hms x y * p (z - y) *
      ENNReal.ofReal (w (⟨s+1, Nat.succ_pos s⟩, z)).val /
      pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.B5
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
