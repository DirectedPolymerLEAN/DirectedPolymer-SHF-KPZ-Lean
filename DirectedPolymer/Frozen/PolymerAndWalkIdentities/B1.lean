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
import DirectedPolymer.PolymerAndWalkIdentities.Providers.B1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem polymerMeasure_future_given_past : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsN : s ≤ N) (y : LatticeSite d)
    (A : Set (PathIncrements d (s - m))),
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let E := {a | pathPosition m N x a ⟨s, hms, hsN⟩ = y ∧
    pathSegmentIncrements m N m s le_rfl hms hsN a ∈ A}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hpos : 0 < partitionFunctionWithTerminalCondition p w s N hsN y v)
      (hfin : partitionFunctionWithTerminalCondition p w s N hsN y v ≠ ∞),
      PMF.map (pathSegmentIncrements m N s N hms hsN le_rfl) (μ.filter E h) =
        polymerMeasureWithTerminalCondition p w s N hsN y v hpos hfin
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.B1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
