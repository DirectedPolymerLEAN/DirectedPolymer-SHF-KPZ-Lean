-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import DirectedPolymer.WalkBounds.Providers.A1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer
public section

theorem kolmogorov_maximal_inequality : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
  (hIndep : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
  (hMean : ∀ i, (∫ η, X i η ∂P) = 0) (r : ℝ) (hr : 0 < r),
  P.real {η | ∃ k : ℕ, k ≤ n ∧
    r ≤ ‖∑ i : Fin n, if i.val < k then X i η else 0‖} ≤
    (∑ i : Fin n, ∫ η, ‖X i η‖ ^ 2 ∂P) / r ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WalkBounds.Providers.kolmogorov_maximal_inequality
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
