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

import DirectedPolymer.WalkBounds.Providers.B5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem referenceWalk_coarseLatticeCell_fractional_moment_tail : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c)
  (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε),
  ∃ R : ℕ, 0 < R ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2) (u : LatticeSite d),
      let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
      (∑' y : {y : LatticeSite d // (R : ℝ) ≤ ‖y‖},
        (⨆ x : ↥(coarseLatticeCell l u),
          μ {a | pathPosition 0 n.val x.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
            coarseLatticeCell l (u + y.val)}) ^ θ) ≤ ENNReal.ofReal ε
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WalkBounds.Providers.referenceWalk_coarseLatticeCell_fractional_moment_tail
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
