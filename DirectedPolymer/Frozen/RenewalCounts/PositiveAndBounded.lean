-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

public import DirectedPolymer.Renewal.RenewalCountLaplaceTransform
import DirectedPolymer.RenewalCounts.Providers.PositiveAndBounded

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

theorem renewalCountLaplaceTransform_pos_and_le_one : (
∀ (K : PMF ℕ+) (a : ℝ) (n : ℕ),
  0 < renewalCountLaplaceTransform K a n ∧
    (0 ≤ a → renewalCountLaplaceTransform K a n ≤ 1)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalCounts.renewalCountLaplaceTransform_pos_and_le_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
