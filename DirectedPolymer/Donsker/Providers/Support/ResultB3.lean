module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.WalkBounds.Proofs.Simple
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

theorem B3 : (
∀ d : ℕ+,
  referenceWalkCovariance (simpleSymmetricStepDistribution d)
    (simpleSymmetricStepDistribution_mean_and_second_moment d).2.1 =
    ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
) := by
  intro d
  let p := simpleSymmetricStepDistribution d
  obtain ⟨hzero, h2, htotal⟩ := simpleSymmetricStepDistribution_mean_and_second_moment d
  have hequal (i j : Fin d.val) :
      (∫ z : LatticeSite d, (z i : ℝ) ^ 2 ∂p.toMeasure) =
      ∫ z : LatticeSite d, (z j : ℝ) ^ 2 ∂p.toMeasure := by
    let e := Equiv.swap i j
    let a : LatticeSite d ≃ LatticeSite d := Equiv.arrowCongr e (Equiv.refl ℤ)
    have ha (z : LatticeSite d) : a z = fun k => z (e.symm k) := rfl
    have hp (z : LatticeSite d) : p (a z) = p z := by
      change (if (∑ k, (a z k).natAbs) = 1 then (((2 * d.val : ℕ) : ℝ≥0∞)⁻¹) else 0) =
        if (∑ k, (z k).natAbs) = 1 then (((2 * d.val : ℕ) : ℝ≥0∞)⁻¹) else 0
      rw [ha, Equiv.sum_comp e.symm (fun k => (z k).natAbs)]
    rw [PMF.integral_eq_tsum p _ (h2 i).integrable_sq, PMF.integral_eq_tsum p _ (h2 j).integrable_sq]
    rw [← a.tsum_eq (fun z => (p z).toReal • (z j : ℝ)^2)]
    apply tsum_congr
    intro z
    rw [hp, ha]
    simp [e]
  have diag (i : Fin d.val) : (∫ z : LatticeSite d, (z i : ℝ)^2 ∂p.toMeasure) = (d.val : ℝ)⁻¹ := by
    have hd : (d.val : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
    rw [integral_finsetSum _ (fun j _ => (h2 j).integrable_sq)] at htotal
    have hn : (d.val : ℝ) * (∫ z : LatticeSite d, (z i : ℝ)^2 ∂p.toMeasure) = 1 := by
      rw [← htotal]
      trans ∑ _j : Fin d.val, (∫ z : LatticeSite d, (z i : ℝ)^2 ∂p.toMeasure)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => hequal i j
    apply mul_left_cancel₀ hd
    rw [hn, mul_inv_cancel₀ hd]
  ext i j
  simp only [referenceWalkCovariance, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  rw [covariance_eq_sub (h2 i) (h2 j), hzero, zero_mul, sub_zero]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, mul_one, ← pow_two]
    exact diag i
  rw [show (if i = j then (1 : ℝ) else 0) = 0 by simp [hij], mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [DirectedPolymer.Internal.WalkBounds.Proofs.step_unit d] with z hz
  have hu := Finset.sum_le_sum_of_subset (f := fun k => (z k).natAbs)
    (Finset.subset_univ ({i,j} : Finset (Fin d.val)))
  rw [Finset.sum_pair hij,hz] at hu
  rcases (by omega : z i = 0 ∨ z j = 0) with h|h <;> simp [h]

end
end DirectedPolymer.Internal.Donsker.Proofs
