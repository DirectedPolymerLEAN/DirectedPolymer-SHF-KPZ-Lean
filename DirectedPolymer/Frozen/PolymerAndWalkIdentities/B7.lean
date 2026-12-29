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
import DirectedPolymer.PolymerAndWalkIdentities.Providers.B7

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem backwardPolymerTransitionProbability_chapmanKolmogorov : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m u (hms.trans hsu) x z)
    (hf : pointToPointPartitionFunction p w m u (hms.trans hsu) x z ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (a : LatticeSite d),
  backwardPolymerTransitionProbability p w m s u hms hsu x z hp hf a =
    ∑' y : LatticeSite d,
      if h : 0 < pointToPointPartitionFunction p w m t (hms.trans hst) x y ∧
             pointToPointPartitionFunction p w m t (hms.trans hst) x y ≠ ∞ then
        backwardPolymerTransitionProbability p w m t u (hms.trans hst) htu x z hp hf y *
        backwardPolymerTransitionProbability p w m s t hms hst x y h.1 h.2 a
      else 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.B7
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
