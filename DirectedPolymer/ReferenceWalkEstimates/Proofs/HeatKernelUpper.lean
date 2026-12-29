module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelBlocking
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelSmoothingComponent
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentitiesConvolution
import Mathlib.Tactic

/-! The general concentration estimate for an arbitrary increment PMF.
A finite set of positive atoms supplies the smoothing component. All choices
precede the time interval and the starting and ending sites. -/

set_option autoImplicit false
open scoped BigOperators ENNReal Classical
open DirectedPolymer.ReferenceWalkEstimates
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem transitionProbability_upper : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (r : ℕ),
  r ≤ stepDistributionSupportAffineDimension p →
  ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ) (hmn : m ≤ n), m < n →
      ∀ (x y : LatticeSite d),
        referenceWalkTransitionProbability p m n hmn x y ≤
          ENNReal.ofReal
            (C * Real.rpow ((n - m : ℕ) : ℝ) (-(r : ℝ) / 2))
) := by
  intro d p r hr
  by_cases hr0 : r = 0
  · subst r
    refine ⟨1, zero_lt_one, ?_⟩
    intro m n hmn _ x y
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_eq_pow, Real.rpow_zero, mul_one,
      ENNReal.ofReal_one]
    rw [transition_eq_endpointProbability]
    exact endpointProbability_le_one p (n - m) (y - x)
  · let k := stepDistributionSupportAffineDimension p
    have hk : 0 < k := lt_of_lt_of_le (Nat.pos_of_ne_zero hr0) hr
    obtain ⟨q, hq0, hq1, ν, hν, hνbound, hcomponent⟩ := exists_smoothing_component p
    have hmass : ConvolutionKernel.mass (ConvolutionKernel.ofFunction p) = 1 := by
      simp only [ConvolutionKernel.mass, ConvolutionKernel.coeff_ofFunction, PMF.tsum_coe]
    obtain ⟨C, hC, hbound⟩ := ConvolutionKernel.upper_of_smoothing_component
      (ConvolutionKernel.ofFunction p) ν hmass hν (2 * k) (by omega)
      q hq0 hq1 k hcomponent hνbound
    refine ⟨C, hC, ?_⟩
    intro m n hmn hmnlt x y
    have hn : 0 < n - m := Nat.sub_pos_of_lt hmnlt
    have hn1 : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast hn
    have hrR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr
    have he : -(k : ℝ) / 2 ≤ -(r : ℝ) / 2 :=
      div_le_div_of_nonneg_right (neg_le_neg hrR) (by norm_num)
    rw [transition_eq_endpointProbability, endpointProbability_eq_coeff_pow]
    apply (hbound (n - m) hn (y - x)).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 he) hC.le)

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
