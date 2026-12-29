module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC3_2
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Proofs
public section

variable {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ ξ' : ι → Ω → ℝ}
  {ψ φ : Finset ι → ℝ} {X Y : Ω → ℝ}

variable {α : Type*}

theorem total (p : PMF α) : HasSum (fun a => (p a).toReal) 1 := by
  have he := ENNReal.tsum_toReal_eq p.apply_ne_top
  rw [p.tsum_coe,ENNReal.toReal_one] at he
  exact he.symm ▸ (ENNReal.summable_toReal (show ∑' a, p a ≠ ∞ by simp)).hasSum

theorem uniform_bound (p : PMF α) (S : α → Finset ι) (n : ℕ)
    (hS : ∀ a, p a ≠ 0 → (S a).card ≤ n) (r : ℝ) :
    Summable (fun a => |(p a).toReal| * ∏ _i ∈ S a, Real.sqrt (1 + |r|)) := by
  refine ((total p).summable.mul_right (Real.sqrt (1 + |r|) ^ n)).of_norm_bounded fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  simp only [Finset.prod_const,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg, abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))) (hS a ha)) ENNReal.toReal_nonneg

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
