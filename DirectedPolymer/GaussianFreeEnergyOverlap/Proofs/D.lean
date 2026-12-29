module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.B
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitCalculus
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitConvex
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

theorem tendsto_expected_full_path_overlap_of_differentiable_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (hv : 0 < v) (β : ℝ) (hβ : β ≠ 0),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let F : ℝ → ℝ := fun t => normalizedFreeEnergy p ν t
    (integrable_exp_mul_gaussianReal t) hAbs
  let R : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  DifferentiableAt ℝ F β →
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (R N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, R N η ∂P) atTop
    (𝓝 (-deriv F β / ((v : ℝ) * β)))
) := by
  intro d Ω instΩ p μ v P instP ω hIndep hLaw x hv β hβ ν hAbs F R hF
  have hB := hasDerivAt_normalizedFiniteFreeEnergy_gaussian p μ v P ω hIndep hLaw x
  refine ⟨ae_all_iff.mpr (fun N => (hB N).1.mono (fun _ he => he β)),
    fun N => (hB N).2.1 β, ?_⟩
  let f : ℕ+ → ℝ → ℝ := fun N t =>
    normalizedFiniteFreeEnergy p ν t (integrable_exp_mul_gaussianReal t) hAbs P ω hLaw hIndep x N
  have hc (N : ℕ+) : ConvexOn ℝ Set.univ (fun t => f N t + cgf id ν t) :=
    convexOn_original_finite p ν integrable_exp_mul_gaussianReal hAbs P ω hLaw hIndep x N (hB N).1
  have hlimit (t : ℝ) : Tendsto (fun N => f N t) atTop (𝓝 (F t)) :=
    (normalizedFreeEnergy_characterization p ν t (integrable_exp_mul_gaussianReal t)
      hAbs P ω hLaw hIndep).1 x
  have hd (N : ℕ+) :
      HasDerivAt (f N) (-((v : ℝ) * β) * (∫ η, R N η ∂P)) β := by
    rw [← neg_mul]
    exact (hB N).2.2.2 β
  exact normalized_derivative_limit hc hlimit hd (differentiableAt_gaussian_cgf μ v β) hF
    (mul_ne_zero (NNReal.coe_ne_zero.mpr hv.ne') hβ)

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
