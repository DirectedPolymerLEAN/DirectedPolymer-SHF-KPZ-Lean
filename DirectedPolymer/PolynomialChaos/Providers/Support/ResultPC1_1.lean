module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Products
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

theorem PC1_1 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₂ : ∀ i, MemLp (ξ i) 2 P) (h₂' : ∀ i, MemLp (ξ' i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0) (A B : Finset ι),
  MemLp (chaosMonomial ξ A) 2 P ∧ MemLp (chaosMonomial ξ' B) 2 P ∧
  (∫ η, chaosMonomial ξ A η * chaosMonomial ξ' B η ∂P) =
    if A = B then ∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P else 0
) := by
  intro ι Ω m P hP ξ ξ' hi h h' h₀ h₀' A B
  refine ⟨mono_mem (hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst)) h A,
    mono_mem (hi.comp (fun _ => Prod.snd) (fun _ => measurable_snd)) h' B, ?_⟩
  rw [factor_pair hi h h']
  split
  next he =>
    subst B
    rw [Finset.union_idempotent]
    exact Finset.prod_congr rfl fun i hiA => by simp only [ite_eq_left hiA]
  next he =>
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra! hh
      exact he (Finset.ext hh)
    by_cases hA : i ∈ A
    · have hB : i ∉ B := by tauto
      exact Finset.prod_eq_zero (Finset.mem_union_left B hA) (by simp [hA, hB, h₀])
    · have hB : i ∈ B := by tauto
      exact Finset.prod_eq_zero (Finset.mem_union_right A hB) (by simp [hA, hB, h₀'])

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
