module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Mass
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

theorem PC3_3 : (
∀ {ι : Type uι} [DecidableEq ι] {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (σSq : ℝ)
  (hv : ∀ i, ∫ η, (ξ i η) ^ 2 ∂P = σSq)
  {α : Type uα} (p : PMF α) (S : α → Finset ι) (n : ℕ) (hS : ∀ a, p a ≠ 0 → (S a).card ≤ n),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then (p a).toReal else 0
  let W := fun a η => (p a).toReal * ∏ i ∈ S a, (1 + ξ i η)
  let Z := fun η => ∑' a, W a η
  let ψk := fun (k : ℕ) (A : Finset ι) => if A.card = k then ψ A else 0
  let M := fun z : α × α => (p z.1).toReal * (p z.2).toReal
  let L := fun z : α × α => (S z.1 ∩ S z.2).card
  (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
  HasPolynomialChaos P ξ ψ Z ∧ (∫ η, Z η ∂P) = 1 ∧
  HasSum (fun z => M z * (1 + σSq) ^ L z) (∫ η, (Z η) ^ 2 ∂P) ∧
  ∃ Y : ℕ → Ω → ℝ,
    (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    (Z =ᵐ[P] fun η => ∑ k ∈ Finset.range (n + 1), Y k η) ∧
    ∀ k : ℕ, Summable (fun A => (ψk k A) ^ 2) ∧
      Summable (fun z => M z * (Nat.choose (L z) k : ℝ)) ∧
      (∫ η, (Y k η) ^ 2 ∂P) = σSq ^ k * (∑' A, (ψk k A) ^ 2) ∧
      (∑' A, (ψk k A) ^ 2) = ∑' z, M z * (Nat.choose (L z) k : ℝ)
) := by
  intro ι inst Ω m P hp ξ hi h₂ h₀ σSq hv α p S n hS ψ W Z ψk M L
  let c := fun a => (p a).toReal
  have hv' (i) : (∫ η, ξ i η ^ 2 ∂P) = |σSq| := by
    rw [← hv i,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hc := uniform_bound p S n hS
  have hs := PC3_1 P ξ hi h₂ h₀ c S (by simp only [hv']; exact hc σSq)
  have hx : HasPolynomialChaos P ξ ψ Z := hs.2.2.1
  refine ⟨hs.2.1,hx,hs.2.2.2.trans (total p).tsum_eq,?_,?_⟩
  · have hf := PC3_2 c S c S (fun _ => σSq) (hc σSq) (hc σSq)
    have hm := (PC1_3 P ξ hi h₀ ψ Z hx).2.1
    have he := hm.unique (hf.2.1.congr_fun fun A => by simp only [hv,← sq]; rfl)
    rw [he]
    exact hf.1.hasSum.congr_fun fun z => by simp only [L,M,c,Finset.prod_const]
  · obtain ⟨Y,hy,_,_,_,hy2,_⟩ := PC2_3 P ξ hi h₀ ψ Z hx
    refine ⟨Y,hy,?_,?_⟩
    · have hu := fin_exp (mono_mem hi h₂) hy (Finset.range (n + 1))
      refine (PC1_5 P ξ hi h₀ _ _ hx _ _ hu).mpr fun A _ => ?_
      by_cases ha : A.card ≤ n
      · simp [Finset.sum_ite_eq,ha]
      have hz : ψ A = 0 := by
        refine HasSum.tsum_eq (hasSum_zero.congr_fun fun a => ?_)
        by_cases he : p a = 0
        · simp [he]
        · simp [show ¬ A ⊆ S a from fun h => ha ((Finset.card_le_card h).trans (hS a he))]
      simp [hz]
    · intro k
      have hd := (PC3_2 c S c S (fun _ => 1) (hc 1) (hc 1)).2.2 k
      have hh : Summable (fun z => M z * (Nat.choose (L z) k : ℝ)) := by
        simpa [M,L,c,Finset.card_powersetCard] using hd.1
      have he : HasSum (fun A => (ψk k A)^2) (∑' z, M z * (Nat.choose (L z) k : ℝ)) := by
        have hr := hd.2.congr_fun (g := fun A => (ψk k A)^2) (fun A => by
          by_cases ha : A.card = k <;> simp [ψk,ψ,c,ha,sq])
        simpa [M,L,c,Finset.card_powersetCard] using hr
      refine ⟨he.summable,hh,?_,he.tsum_eq⟩
      refine (hy2 k).unique ((he.summable.hasSum.mul_left (σSq ^ k)).congr_fun fun A => ?_)
      by_cases ha : A.card = k <;> simp [ψk,ha,hv,Finset.prod_const,mul_comm]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
