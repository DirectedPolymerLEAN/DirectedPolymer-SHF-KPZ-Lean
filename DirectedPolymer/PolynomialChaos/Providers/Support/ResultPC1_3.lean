module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Moments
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

theorem PC1_3 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let w := fun A => (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P)
  (∫ η, X η ∂P) = ψ ∅ ∧
  HasSum w (∫ η, (X η) ^ 2 ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (Var[X; P])
) := by
  intro ι Ω m P hp ξ hi h₀ ψ X hx
  have hs := pair_limit (dup_indep hi) h₀ h₀ hx hx
  simp only [← sq] at hs
  have hm := chaos_mean hi h₀ hx
  refine ⟨hm, hs, ?_⟩
  rw [variance_eq_sub (ltwo hx), hm]
  simpa only [Finset.prod_empty, mul_one, Pi.pow_apply] using excise hs

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
