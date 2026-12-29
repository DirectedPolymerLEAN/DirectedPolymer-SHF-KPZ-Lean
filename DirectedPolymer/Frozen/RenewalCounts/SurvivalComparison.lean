-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

public import DirectedPolymer.Renewal.RenewalCountLaplaceTransform
import DirectedPolymer.RenewalCounts.Providers.SurvivalComparison

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

theorem renewalCountLaplaceTransform_le_of_survival_le : (
∀ (K J : PMF ℕ+),
  (∀ m : ℕ+, (∑' r : ℕ+, if m ≤ r then (K r).toReal else 0) ≤
    ∑' r : ℕ+, if m ≤ r then (J r).toReal else 0) →
  ∀ (a : ℝ), 0 ≤ a → ∀ n : ℕ,
    renewalCountLaplaceTransform K a n ≤ renewalCountLaplaceTransform J a n
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalCounts.renewalCountLaplaceTransform_le_of_survival_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
