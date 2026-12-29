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
import DirectedPolymer.PolymerAndWalkIdentities.Providers.A6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (a b : ℕ) (hma : m < a) (hab : a ≤ b) (hbN : b ≤ N),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let time := fun k : ↥(Finset.Icc a b) =>
    (⟨k.val, lt_of_le_of_lt (Nat.zero_le m)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+)
  let partialDerivative := fun (k : ↥(Finset.Icc a b)) (y : LatticeSite d) =>
    deriv (fun r : ℝ => Real.log
      (partitionFunctionWithTerminalCondition p
        (gibbsFactor β (Function.update ω (time k, y) r)) m N hmN x v).toReal)
      (ω (time k, y))
  (∀ k, Summable (fun y => (partialDerivative k y) ^ 2)) ∧
  (∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d, (partialDerivative k y) ^ 2) =
    β ^ 2 * ∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d,
      ((PMF.map (fun z => pathPosition m N x z
        ⟨k.val, hma.le.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩) μ y).toReal) ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers.A6
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
