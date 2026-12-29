module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.A2

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers
@[expose] public section


theorem tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (hv : 0 < v) (β : ℝ) (hβ : β ≠ 0),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let R : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  normalizedFreeEnergy p ν β (integrable_exp_mul_gaussianReal β) hAbs = 0 →
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (R N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, R N η ∂P) atTop (𝓝 0)
) :=
  @DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers
