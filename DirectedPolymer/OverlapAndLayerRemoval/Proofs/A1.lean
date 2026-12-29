module
public import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.B
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitConvex
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Differentiation
public import Mathlib.Analysis.Convex.Deriv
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

open DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
  (convexOn_original_finite normal_deriv)

/-- The supporting line lies below a convex function on either side of the
point of differentiation. The case of zero displacement is included. -/
theorem tangent_le_of_convex_on_univ {f : ℝ → ℝ} {β c : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hd : HasDerivAt f c β) (t : ℝ) :
    f β + c * (t - β) ≤ f t := by
  rcases lt_trichotomy β t with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp only [sub_self, mul_zero, add_zero, le_refl]
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

/-- Apply the tangent inequality to the original free energy at the
parameter β − βr. The Gaussian cumulant is quadratic, so this choice
eliminates the linear term and does not divide by the variance or β. -/
theorem gaussian_overlap_bound (f : ℝ → ℝ) (μ : ℝ) (v : ℝ≥0) (β r : ℝ)
    (hu : ∀ t, f t ≤ 0)
    (hc : ConvexOn ℝ Set.univ (fun t => f t + cgf id (gaussianReal μ v) t))
    (hd : HasDerivAt f (-(v : ℝ) * β * r) β) :
    (v : ℝ) * β ^ 2 / 2 * r ^ 2 ≤ -f β := by
  have h := tangent_le_of_convex_on_univ hc (hd.add (normal_deriv μ v β)) (β - β * r)
  simp only [cgf, mgf_id_gaussianReal, Real.log_exp] at h
  linarith only [h, hu (β - β * r)]

theorem expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (N : ℕ+) (β : ℝ),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let F := normalizedFiniteFreeEnergy p ν β (integrable_exp_mul_gaussianReal β)
    hAbs P ω hLaw hIndep x N
  let R : Ω → ℝ := fun η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
    0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧
  (v : ℝ) * β ^ 2 / 2 * (∫ η, R η ∂P) ^ 2 ≤ -F
) :=
by
  intro d Ω instΩ p μ v P instP ω hIndep hLaw x N β ν hAbs F R
  obtain ⟨hf, hi, _, hd⟩ :=
    hasDerivAt_normalizedFiniteFreeEnergy_gaussian p μ v P ω hIndep hLaw x N
  refine ⟨hf.mono (fun _ he => he β), hi β, ?_⟩
  let f := fun t => normalizedFiniteFreeEnergy p ν t (integrable_exp_mul_gaussianReal t)
    hAbs P ω hLaw hIndep x N
  exact gaussian_overlap_bound f μ v β (∫ η, R η ∂P)
    (fun t => (normalizedFiniteFreeEnergy_bounds p ν t (integrable_exp_mul_gaussianReal t)
      hAbs P ω hLaw hIndep x N).2)
    (convexOn_original_finite p ν integrable_exp_mul_gaussianReal hAbs P ω hLaw hIndep x N hf)
    (hd β)

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
