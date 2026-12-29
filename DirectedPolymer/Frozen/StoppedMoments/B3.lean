-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Weighted sums, first crossings and weak disorder. Approved 19 December 2026, B3. -/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.StoppedMoments.FirstCrossingTime
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing

import DirectedPolymer.StoppedMoments.Providers.B3
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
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


theorem normalizedPointToPlane_moment_le_single_site_moment_pow : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (r : ℝ) (hr : 1 ≤ r)
  (hExpR : Integrable (fun y : ℝ => Real.exp ((r * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (N : ℕ),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let M := ∫⁻ y, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp y).val) ^ r ∂ν
  M < ∞ ∧ (∫⁻ ζ, (W N ζ) ^ r ∂P) ≤ M ^ N
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StoppedMoments.Providers.B3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
