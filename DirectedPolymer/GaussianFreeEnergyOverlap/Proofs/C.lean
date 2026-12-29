module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.B
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitCalculus
import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationCore
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

theorem neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (N : ℕ+),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let F : ℝ → ℝ := fun β => normalizedFiniteFreeEnergy p ν β
    (integrable_exp_mul_gaussianReal β) hAbs P ω hLaw hIndep x N
  let R : ℝ → Ω → ℝ := fun β η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  (∀ᵐ η ∂P, ∀ β : ℝ,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ β : ℝ, Integrable (R β) P) ∧
  let g : ℝ → ℝ := fun t => (v : ℝ) * t * (∫ η, R t η ∂P)
  ∀ β : ℝ, IntervalIntegrable g volume 0 β ∧
    -F β = ∫ t in (0 : ℝ)..β, g t
) := by
  intro d Ω instΩ p μ v P instP ω hIndep hLaw x N ν hAbs F R
  obtain ⟨hf, hi, hc, hd⟩ := hasDerivAt_normalizedFiniteFreeEnergy_gaussian p μ v P ω hIndep hLaw x N
  refine ⟨hf, hi, ?_⟩
  intro g β
  have hz : F 0 = 0 := by
    simp only [F, normalizedFiniteFreeEnergy, L2AndConcentration.Proofs.normalized_zero_beta,
      ENNReal.toReal_one, Real.log_one, integral_zero, zero_div]
  have hcR : Continuous (fun t : ℝ => ∫ η, R t η ∂P) := hc
  have hg : Continuous g := (continuous_const.mul continuous_id').mul hcR
  apply integral_of_overlap_derivative F g hz hg _ β
  intro t
  have he : -(g t) = -(v : ℝ) * t * (∫ η, R t η ∂P) := by
    simp only [g, neg_mul]
  rw [he]
  exact hd t

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
