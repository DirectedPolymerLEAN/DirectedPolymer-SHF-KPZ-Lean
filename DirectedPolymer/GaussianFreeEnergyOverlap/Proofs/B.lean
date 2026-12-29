module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Response
import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Differentiation
import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitAverage
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

theorem hasDerivAt_normalizedFiniteFreeEnergy_gaussian : (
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
  Continuous (fun β : ℝ => ∫ η, R β η ∂P) ∧
  ∀ β : ℝ, HasDerivAt F (-(v : ℝ) * β * (∫ η, R β η ∂P)) β
) :=
  by
  intro d Ω instΩ p μ v P instP ω hIndep hLaw x N ν hAbs F R
  have hf := ae_every p x N P μ v ω hIndep hLaw
  have hm : AEMeasurable (fun η j => ω j η) P :=
    AEMeasurable.of_eval (fun j => (hLaw j).aemeasurable_fst)
  obtain ⟨hint,hcont,havg⟩ := overlap_integrals p x N P ω hm hf
  refine ⟨hf, hint, hcont, ?_⟩
  intro β
  have hF : F = fun s => (∫ η, Real.log
      (partition p x N s (fun j => ω j η)).toReal ∂P) / (N : ℝ) - cgf id ν s := by
    funext s
    exact eq_sub_of_add_eq (normalizedFinite_plus_cgf p ν s
      (integrable_exp_mul_gaussianReal s) hAbs P ω hLaw hIndep x N)
  rw [hF]
  have h := ((log_mean_deriv p x N P μ v ω hIndep hLaw β).div_const (N : ℝ)).sub
    (normal_deriv μ v β)
  change HasDerivAt _ (-(v : ℝ) * β *
    (∫ η, fullOverlap p x N β (fun j => ω j η) ∂P)) β
  rw [havg β]
  convert h using 1
  rw [mean_score p x N P μ v ω hIndep hLaw β]
  have hN : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr N.pos)
  field_simp
  ring

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
