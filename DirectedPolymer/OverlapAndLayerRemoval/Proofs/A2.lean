module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.A1
import Mathlib.Tactic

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
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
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
by
  intro d Ω instΩ p μ v P instP ω hIndep hLaw x hv β hβ ν hAbs R hF
  have h (N : ℕ+) :=
    expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian
      p μ v P ω hIndep hLaw x N β
  refine ⟨ae_all_iff.mpr (fun N => (h N).1), fun N => (h N).2.1, ?_⟩
  let f : ℕ+ → ℝ := fun N =>
    normalizedFiniteFreeEnergy p ν β (integrable_exp_mul_gaussianReal β) hAbs P ω hLaw hIndep x N
  have hf : Tendsto f atTop (𝓝 0) := by
    rw [← hF]
    exact (normalizedFreeEnergy_characterization p ν β
      (integrable_exp_mul_gaussianReal β) hAbs P ω hLaw hIndep).1 x
  let c := (v : ℝ) * β ^ 2 / 2
  have hc : 0 < c := div_pos (mul_pos (NNReal.coe_pos.mpr hv) (sq_pos_of_ne_zero hβ)) zero_lt_two
  have hs : Tendsto (fun N => (∫ η, R N η ∂P) ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun N => -f N / c) atTop (𝓝 0) := by
      simpa only [neg_zero, zero_div] using hf.neg.div_const c
    refine squeeze_zero (fun _ => sq_nonneg _) (fun N => (le_div_iff₀ hc).mpr ?_) ht
    rw [mul_comm]
    exact (h N).2.2
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
