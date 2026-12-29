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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.SmallBeta

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
public section

theorem normalizedPointToPlane_uniform_small_beta_and_weakDisorder : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (hG : referenceWalkCollisionGreenFunction p < ⊤)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν)
  (ε : ℝ) (hε : 0 < ε),
  ∃ b : ℝ, 0 < b ∧ b ≤ a / 2 ∧
  ∀ β ∈ Set.Icc 0 b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p ≤ 1 / 2 ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  WeakDisorder p ν β hExp P ω x ∧
  (⨆ k : ℕ, ∫⁻ η, (W k η) ^ 2 ∂P) ≤ 2 ∧
  (⨆ k : ℕ, ∫⁻ η, ENNReal.ofReal (((W k η).toReal - 1) ^ 2) ∂P) ≤ ENNReal.ofReal ε
) := by
  exact @DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.normalizedPointToPlane_uniform_small_beta_and_weakDisorder

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
