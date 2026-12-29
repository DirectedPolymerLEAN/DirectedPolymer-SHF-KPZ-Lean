module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Group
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

theorem PC2_3 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let ψk := fun (k : ℕ) (A : Finset ι) => if A.card = k then ψ A else 0
  ∃ Y : ℕ → Ω → ℝ, (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    (Y 0 =ᵐ[P] fun _ => ψ ∅) ∧
    HasSum (fun k : ℕ => ∫ η, (Y k η) ^ 2 ∂P) (∫ η, (X η) ^ 2 ∂P) ∧
    (∀ k l, k ≠ l → (∫ η, Y k η * Y l η ∂P) = 0) ∧
    (∀ k, HasSum (fun A => (ψk k A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
      (∫ η, (Y k η) ^ 2 ∂P)) ∧
    (∀ K : ℕ, HasSum (fun k => if K < k then ∫ η, (Y k η) ^ 2 ∂P else 0)
      (∫ η, (X η - ∑ k ∈ Finset.range (K + 1), Y k η) ^ 2 ∂P)) ∧
    Tendsto (fun K => eLpNorm (fun η =>
      X η - ∑ k ∈ Finset.range (K + 1), Y k η) 2 P) atTop (𝓝 0)
) := by
  intro ι Ω m P hp ξ hi h₀ ψ X hx ψk
  have ex (k) : ∃ Y, HasPolynomialChaos P ξ (ψk k) Y := by
    have he : ψk k = {A : Finset ι | A.card = k}.indicator ψ := by
      funext A
      by_cases ha : A.card = k <;> simp [Set.indicator, ψk, ha]
    rw [he]
    exact restrict_exp hx _
  choose Y hy using ex
  let h := mono_mem hi (coords hx)
  have hs := (PC1_3 P ξ hi h₀ ψ X hx).2.1
  have hd (k) := (PC1_3 P ξ hi h₀ _ _ (hy k)).2.1
  refine ⟨Y,hy,?_,?_,?_,hd,?_,?_⟩
  · refine (PC1_5 P ξ hi h₀ _ _ (hy 0) _ _ (constant_exp h (ψ ∅))).mpr ?_
    intro A _
    by_cases he : A = ∅ <;> simp [ψk,he]
  · refine group_sum hs fun k => (hd k).congr_fun fun A => ?_
    by_cases he : A.card = k <;> simp [ψk,he]
  · intro k l hn
    refine (pair_limit (dup_indep hi) h₀ h₀ (hy k) (hy l)).unique ?_
    refine hasSum_zero.congr_fun fun A => ?_
    by_cases he : A.card = k <;> simp [ψk,he,hn]
  · intro K
    have hr := sub_exp hx (fin_exp h hy (Finset.range (K+1)))
    refine group_sum (PC1_3 P ξ hi h₀ _ _ hr).2.1 fun k => ?_
    split
    next hlt =>
      refine (hd k).congr_fun fun A => ?_
      by_cases he : A.card = k
      · simp [ψk,he,Finset.sum_ite_eq, not_le.mpr hlt]
      · simp [ψk,he]
    next hle =>
      refine hasSum_zero.congr_fun fun A => ?_
      by_cases he : A.card = k
      · simp [ψk,he,Finset.sum_ite_eq, not_lt.mp hle]
      · simp [he]
  · let f := fun k => (ltwo (hy k)).toLp (Y k)
    have hsum : HasSum f ((ltwo hx).toLp X) := by
      refine group_sum (expansion hx h) fun k =>
        (expansion (hy k) h).congr_fun fun A => ?_
      by_cases he : A.card = k <;> simp [ψk,he]
    have ht := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact conv_rep (fun K => ∑ k ∈ Finset.range (K+1), f k)
      (fun K η => ∑ k ∈ Finset.range (K+1), Y k η)
      (fun K => coe_series_sum _ f Y (fun k => (ltwo (hy k)).coeFn_toLp)) (ltwo hx) ht

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
