module

public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import Mathlib.Probability.Moments.Variance

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

theorem weight_variance_eq_evariance (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    normalizedDisorderWeightVariance ν β hExp =
      evariance (fun r => (normalizedDisorderWeight ν β hExp r).val) ν := by
  rw [evariance_eq_lintegral_ofReal, (scalar_normalization ν β hExp).2.2]
  rfl

theorem weight_square_integrable_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    Integrable (fun r => (normalizedDisorderWeight ν β hExp r).val ^ 2) ν ↔
      Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν := by
  have heq : (fun r => (normalizedDisorderWeight ν β hExp r).val ^ 2) =
      (fun r : ℝ => Real.exp ((2 * β) * r) * Real.exp (-2 * cgf id ν β)) := by
    funext r
    dsimp only [normalizedDisorderWeight]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)) _

theorem weight_second_moment_eq_one_add_variance (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    (∫⁻ r, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) ^ 2 ∂ν) =
      1 + normalizedDisorderWeightVariance ν β hExp := by
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  have hY : AEStronglyMeasurable Y ν := (scalar_normalization ν β hExp).2.1.1
  have hmean : (∫ r, Y r ∂ν) = 1 := (scalar_normalization ν β hExp).2.2
  have hnonneg (r : ℝ) : 0 ≤ Y r := (normalizedDisorderWeight ν β hExp r).property.le
  rw [weight_variance_eq_evariance]
  change (∫⁻ r, (ENNReal.ofReal (Y r)) ^ 2 ∂ν) = 1 + evariance Y ν
  have henorm (r : ℝ) : ‖Y r‖ₑ = ENNReal.ofReal (Y r) := Real.enorm_of_nonneg (hnonneg r)
  by_cases hL2 : MemLp Y 2 ν
  · have hm : (∫⁻ r, (ENNReal.ofReal (Y r)) ^ 2 ∂ν) =
        ENNReal.ofReal (∫ r, Y r ^ 2 ∂ν) := by
      simp_rw [← ENNReal.ofReal_pow (hnonneg _)]
      exact (ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
        (.of_forall fun r => sq_nonneg (Y r))).symm
    rw [hm, ← ofReal_variance hL2]
    have hv := variance_eq_sub hL2
    rw [hmean, one_pow] at hv
    change variance Y ν = (∫ r, Y r ^ 2 ∂ν) - 1 at hv
    have hs : (∫ r, Y r ^ 2 ∂ν) = 1 + variance Y ν := by linarith only [hv]
    rw [hs, ENNReal.ofReal_add (by positivity) (variance_nonneg _ _), ENNReal.ofReal_one]
  · have hv := evariance_eq_top hY hL2
    have hdef := evariance_def' hY
    simp_rw [henorm] at hdef
    rw [hmean, one_pow, ENNReal.ofReal_one, hv] at hdef
    have hm : (∫⁻ r, (ENNReal.ofReal (Y r)) ^ 2 ∂ν) = ⊤ :=
      (ENNReal.sub_eq_top_iff.mp hdef.symm).1
    rw [hm, hv, add_top]

theorem weight_variance_finite_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    normalizedDisorderWeightVariance ν β hExp ≠ ⊤ ↔
      Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν := by
  rw [weight_variance_eq_evariance, ← lt_top_iff_ne_top,
    evariance_lt_top_iff_memLp (scalar_normalization ν β hExp).2.1.1,
    memLp_two_iff_integrable_sq (scalar_normalization ν β hExp).2.1.1,
    weight_square_integrable_iff]

theorem weight_variance_eq_cgf (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) :
    normalizedDisorderWeightVariance ν β hExp =
      ENNReal.ofReal (Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) - 1) := by
  have hsq := (weight_square_integrable_iff ν β hExp).mpr hExpTwo
  have hY : MemLp (fun r => (normalizedDisorderWeight ν β hExp r).val) 2 ν :=
    (memLp_two_iff_integrable_sq (scalar_normalization ν β hExp).2.1.1).mpr hsq
  rw [weight_variance_eq_evariance, ← ofReal_variance hY, variance_eq_sub hY,
    (scalar_normalization ν β hExp).2.2, one_pow]
  congr 2
  change (∫ r, Real.exp (β * r - cgf id ν β) ^ 2 ∂ν) = _
  have heq (r : ℝ) : Real.exp (β * r - cgf id ν β) ^ 2 =
      Real.exp ((2 * β) * r) * Real.exp (-2 * cgf id ν β) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [integral_mul_const]
  change mgf id ν (2 * β) * Real.exp (-2 * cgf id ν β) = _
  rw [← exp_cgf (X := id) (μ := ν) (t := 2 * β) hExpTwo,
    ← Real.exp_add]
  congr 1
  ring

theorem weight_second_moment_and_variance : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  (∫⁻ r, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) ^ 2 ∂ν) =
    1 + normalizedDisorderWeightVariance ν β hExp ∧
  (normalizedDisorderWeightVariance ν β hExp ≠ ⊤ ↔
    Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) ∧
  ∀ hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν,
    normalizedDisorderWeightVariance ν β hExp =
      ENNReal.ofReal (Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) - 1)
) := by
  intro ν _ β hExp
  exact ⟨weight_second_moment_eq_one_add_variance ν β hExp,
    weight_variance_finite_iff ν β hExp, weight_variance_eq_cgf ν β hExp⟩

end
end DirectedPolymer.Internal.CollisionSecondMoments
