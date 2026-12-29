-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
import DirectedPolymer.PredictiveOverlapAndSecondMoments.Providers.A1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

theorem weightedMean_log_expectation_and_second_moment_le : (
∀ (B : ℝ) (hB : 1 ≤ B),
  ∃ C : ℝ, 0 < C ∧
  ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hIndep : iIndepFun Y P)
  (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1)
  (hY2 : ∀ i, Integrable (fun η => Y i η ^ 2) P)
  (hB2 : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
  (hLog2 : ∀ i, Integrable (fun η => (max 0 (-Real.log (Y i η))) ^ 2) P)
  (hBL : ∀ i, (∫ η, (max 0 (-Real.log (Y i η))) ^ 2 ∂P) ≤ B),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η) ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  Integrable (fun η => (Real.log (Z η)) ^ 2) P ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ C * ∑' i, π i ^ 2 ∧
  (∫ η, (Real.log (Z η)) ^ 2 ∂P) ≤ C * ∑' i, π i ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers.weightedMean_log_expectation_and_second_moment_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
