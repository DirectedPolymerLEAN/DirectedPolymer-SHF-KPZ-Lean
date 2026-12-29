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

import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

theorem normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  ((∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
    MemLp (fun η => (Wlim η).toReal) 2 P ∧
    Tendsto (fun k : ℕ => eLpNorm
      (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)) ↔
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1
) := by
  intro d Ω _ p ν _ β hExp P _ ω hi hl m x
  exact (normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2
    p ν β hExp P ω hi hl m x).symm.trans
    (normalizedPointToPlane_second_moment_limit_and_criterion p ν β hExp P ω hi hl m x).2.2.2

theorem normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  (∫⁻ η, (Wlim η) ^ 2 ∂P) = (1 - normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p)⁻¹
) := by
  intro d Ω _ p ν _ β hExp P _ ω hi hl m x hSmall
  have hs := normalizedPointToPlane_second_moment_limit_and_criterion p ν β hExp P ω hi hl m x
  exact (normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error
    p ν β hExp P ω hi hl m x (hs.2.2.2.mpr hSmall)).1.trans hs.2.1

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
