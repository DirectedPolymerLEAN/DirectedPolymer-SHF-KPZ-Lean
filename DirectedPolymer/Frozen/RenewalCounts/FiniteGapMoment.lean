-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

public import DirectedPolymer.Renewal.RenewalCountLaplaceTransform
import DirectedPolymer.RenewalCounts.Providers.FiniteGapMoment

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

theorem renewalCountLaplaceTransform_le_of_finite_gap_moment : (
∀ (K : PMF ℕ+) (a q : ℝ), 0 ≤ a → 0 < q → q ≤ 1 →
  letI : MeasurableSpace ℕ+ := ⊤
  MeasureTheory.Integrable (fun r : ℕ+ => Real.rpow (r : ℝ) q) K.toMeasure →
  ∀ (n : ℕ), 0 < n → ∀ (k : ℕ), k ≤ n →
    renewalCountLaplaceTransform K a n ≤
      Real.exp (-a * (k : ℝ)) +
        (k : ℝ) * (∫ r : ℕ+, Real.rpow (r : ℝ) q ∂K.toMeasure) *
          Real.rpow (n : ℝ) (-q)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalCounts.renewalCountLaplaceTransform_le_of_finite_gap_moment
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
