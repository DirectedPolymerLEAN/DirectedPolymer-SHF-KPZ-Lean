-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

public import DirectedPolymer.Renewal.RenewalCountLaplaceTransform
import DirectedPolymer.RenewalCounts.Providers.FirstGap

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

theorem renewalCountLaplaceTransform_eq_first_gap : (
∀ (K : PMF ℕ+) (a : ℝ) (n : ℕ),
  renewalCountLaplaceTransform K a n =
    (∑' r : ℕ+, if n < (r : ℕ) then (K r).toReal else 0) +
      Real.exp (-a) *
        ∑ j : Fin n,
          (K ⟨j.val + 1, Nat.succ_pos j.val⟩).toReal *
            renewalCountLaplaceTransform K a (n - (j.val + 1))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalCounts.renewalCountLaplaceTransform_eq_first_gap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
