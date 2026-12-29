-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

public import DirectedPolymer.Renewal.RenewalCountLaplaceTransform
import DirectedPolymer.RenewalCounts.Providers.QuadraticGapBoundDecay

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

theorem tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound : (
∀ (K : PMF ℕ+) (B : ℝ), 0 < B →
  (∀ r : ℕ+, (K r).toReal ≤ B / (r : ℝ) ^ 2) →
  ∀ (c δ₁ δ₂ : ℝ), 0 < c → 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
    Tendsto
      (fun n : ℕ+ => Real.rpow (n : ℝ) (1 - δ₂) *
        renewalCountLaplaceTransform K (c * Real.rpow (n : ℝ) (-δ₁)) (n : ℕ))
      atTop (nhds (0 : ℝ))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.RenewalCounts.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
