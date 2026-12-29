module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Interval

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
public section

theorem normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hNonconstant : ∀ b : ℝ, ¬ (∀ᵐ r ∂ν, r = b))
  (βMin βMax : ℝ) (hPos : 0 < βMin) (hInterval : βMin ≤ βMax)
  (hTwo : Integrable (fun r : ℝ => Real.exp ((2 * βMax) * r)) ν)
  (hNeg : Integrable (fun r : ℝ => (max 0 (-r)) ^ 2) ν),
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ β ∈ Set.Icc βMin βMax, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let I : ℕ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
    else 0
  let A : ℝ := (∑ k ∈ Finset.range (N : ℕ), ∫ η, I k η ∂P) / (N : ℝ)
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ k, Integrable (I k) P) ∧ c * A ≤ -F ∧ -F ≤ C * A
) := by
  exact @DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
