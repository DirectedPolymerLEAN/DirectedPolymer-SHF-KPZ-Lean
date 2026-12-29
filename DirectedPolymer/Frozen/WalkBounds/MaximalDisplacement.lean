-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PathPosition
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt

import DirectedPolymer.WalkBounds.Providers.A2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem referenceWalk_maximal_displacement_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hMean : ∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0)
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) / C ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WalkBounds.Providers.referenceWalk_maximal_displacement_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
