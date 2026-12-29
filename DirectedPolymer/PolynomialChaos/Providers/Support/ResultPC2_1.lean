module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_6
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_2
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

omit [IsProbabilityMeasure P] in
theorem restrict_exp (hx : HasPolynomialChaos P ξ ψ X) (S : Set (Finset ι)) :
    ∃ Y, HasPolynomialChaos P ξ (S.indicator ψ) Y := by
  obtain ⟨_, h, hs⟩ := hx
  have ht := hs.summable.indicator S
  let y := ∑' A, S.indicator (fun A => ψ A • (h A).toLp _) A
  refine ⟨y,Lp.memLp y,h,?_⟩
  rw [Lp.toLp_coeFn]
  refine ht.hasSum.congr_fun fun A => ?_
  by_cases hA : A ∈ S <;> simp [hA]

theorem PC2_1 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (𝒜 : Set (Finset ι)),
  ∃ Y, HasPolynomialChaos P ξ (𝒜.indicator ψ) Y ∧
    HasPolynomialChaos P ξ (𝒜ᶜ.indicator ψ) (fun η => X η - Y η) ∧
    (∫ η, Y η * (X η - Y η) ∂P) = 0 ∧
    HasSum (fun A => if A ∈ 𝒜 then 0 else (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
      (∫ η, (X η - Y η) ^ 2 ∂P)
) := by
  intro ι Ω m P hp ξ hi h₀ ψ X hx S
  obtain ⟨Y, hy⟩ := restrict_exp hx S
  have he : ψ - S.indicator ψ = Sᶜ.indicator ψ := by
    funext A
    by_cases hA : A ∈ S <;> simp [hA]
  have hr := sub_exp hx hy
  rw [he] at hr
  refine ⟨Y,hy,hr,?_,?_⟩
  · refine (pair_limit (dup_indep hi) h₀ h₀ hy hr).unique ?_
    refine hasSum_zero.congr_fun fun A => ?_
    by_cases hA : A ∈ S <;> simp [hA]
  · refine (PC1_3 P ξ hi h₀ _ _ hr).2.1.congr_fun fun A => ?_
    by_cases hA : A ∈ S <;> simp [hA]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
