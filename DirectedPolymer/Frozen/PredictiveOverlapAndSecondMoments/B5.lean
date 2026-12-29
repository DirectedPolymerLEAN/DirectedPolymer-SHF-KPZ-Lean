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
import DirectedPolymer.PredictiveOverlapAndSecondMoments.Providers.B5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers.normalizedPointToPlane_uniform_small_beta_and_weakDisorder
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
