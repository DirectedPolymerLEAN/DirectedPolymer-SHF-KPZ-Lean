-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Weighted sums, first crossings and weak disorder. Approved 19 December 2026, C3. -/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.StoppedMoments.FirstCrossingTime
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing

import DirectedPolymer.StoppedMoments.Providers.C3
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.PolymerComparisons.C4
public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem weakDisorder_iff_exists_uniform_moment_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExpTwo : Integrable (fun y : ℝ => Real.exp ((2 * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν :=
    (le_total 0 β).elim
      (fun h => integrable_exp_mul_of_nonneg_of_le (X := id) hExpTwo h
        ((le_add_of_nonneg_right h).trans (two_mul β).symm.le))
      (fun h => integrable_exp_mul_of_nonpos_of_ge (X := id) hExpTwo h
        ((two_mul β).le.trans (add_le_of_nonpos_right h)))
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ (⨆ N : ℕ, ∫⁻ ζ, (W N ζ) ^ r ∂P) < ∞
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StoppedMoments.Providers.C3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
