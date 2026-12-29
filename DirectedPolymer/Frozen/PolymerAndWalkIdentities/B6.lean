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
import DirectedPolymer.PolymerAndWalkIdentities.Providers.B6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem forwardPolymerTransitionProbability_chapmanKolmogorov : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s u N : ℕ) (hsu : s ≤ u) (huN : u ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (z : LatticeSite d),
  forwardPolymerTransitionProbability p w s u N hsu huN x v hp hf z =
    ∑' y : LatticeSite d,
      if h : 0 < partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ∧
             partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ≠ ∞ then
        forwardPolymerTransitionProbability p w s t N hst (htu.trans huN) x v hp hf y *
        forwardPolymerTransitionProbability p w t u N htu huN y v h.1 h.2 z
      else 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.B6
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
