-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PathPosition
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.SubGaussian
public import DirectedPolymer.ReferenceWalk.CoarseLatticeCell
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import DirectedPolymer.WalkBounds.Providers.B4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem referenceWalk_probability_coarseLatticeCell_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
  (u y x : LatticeSite d) (hx : x ∈ coarseLatticeCell l u),
  let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
  μ.real {a | pathPosition 0 n.val x a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
      coarseLatticeCell l (u + y)} ≤
    2 * (d.val : ℝ) *
      Real.exp (-((max (‖y‖ - 1) 0) ^ 2) / (2 * (c : ℝ)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WalkBounds.Providers.referenceWalk_probability_coarseLatticeCell_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
