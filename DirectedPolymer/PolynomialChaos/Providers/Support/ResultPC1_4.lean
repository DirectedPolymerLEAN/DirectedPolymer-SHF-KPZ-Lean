module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_3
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

theorem PC1_4 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (φ : Finset ι → ℝ) (Y : Ω → ℝ) (hY : HasPolynomialChaos P ξ' φ Y),
  let w := fun A => ψ A * φ A * (∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P)
  HasSum w (∫ η, X η * Y η ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (cov[X, Y; P])
) := by
  intro ι Ω m P hp ξ ξ' hi h₀ h₀' ψ X hx φ Y hy
  have hs := pair_limit hi h₀ h₀' hx hy
  have hm := chaos_mean (ξ := ξ) (hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst)) h₀ hx
  have hn := chaos_mean (ξ := ξ') (hi.comp (fun _ => Prod.snd) (fun _ => measurable_snd)) h₀' hy
  refine ⟨hs, ?_⟩
  rw [covariance_eq_sub (ltwo hx) (ltwo hy), hm, hn]
  simpa only [Finset.prod_empty, mul_one, Pi.mul_apply] using excise hs

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
