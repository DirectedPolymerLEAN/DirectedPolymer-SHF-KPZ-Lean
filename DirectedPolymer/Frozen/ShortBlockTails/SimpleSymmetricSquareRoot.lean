-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Analysis.Real.Sqrt

import DirectedPolymer.ShortBlockTails.Providers.C2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (htail : HasLogarithmicShortBlockTail (simpleSymmetricStepDistribution d)
    ν β hExp P ω),
  ∃ N : ℕ+, (∫ η, Real.sqrt (normalizedPointToPlanePartitionFunction
    (simpleSymmetricStepDistribution d) ν β hExp (fun j => ω j η)
    0 N.val (Nat.zero_le _) 0).toReal ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ (d : ℕ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ShortBlockTails.Providers.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
