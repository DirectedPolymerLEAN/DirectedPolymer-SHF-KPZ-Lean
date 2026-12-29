module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_1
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
theorem inner_L2 (h : MemLp X 2 P) (g : MemLp Y 2 P) :
    ⟪h.toLp X, g.toLp Y⟫ = ∫ η, X η * Y η ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp, g.coeFn_toLp] with η hη gη
  rw [hη,gη, real_inner_comm]
  rfl

omit [IsProbabilityMeasure P] in
theorem coords (hx : HasPolynomialChaos P ξ ψ X) (i : ι) : MemLp (ξ i) 2 P := by
  obtain ⟨_,h,_⟩ := hx
  have e : chaosMonomial ξ {i} = ξ i := by funext η; simp [chaosMonomial]
  exact e ▸ h {i}

omit [IsProbabilityMeasure P] in
theorem ltwo (hx : HasPolynomialChaos P ξ ψ X) : MemLp X 2 P := by
  obtain ⟨h,_⟩ := hx
  exact h

omit [IsProbabilityMeasure P] in
theorem expansion (hx : HasPolynomialChaos P ξ ψ X)
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P) :
    HasSum (fun A => ψ A • (h A).toLp _) ((ltwo hx).toLp _) := by
  obtain ⟨_,_,s⟩ := hx
  exact s

theorem pair_sum (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
    (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0)
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P)
    (g : ∀ A, MemLp (chaosMonomial ξ' A) 2 P)
    (ψ φ : Finset ι → ℝ) (s : Finset (Finset ι)) :
    ⟪∑ A ∈ s, ψ A • (h A).toLp _, ∑ B ∈ s, φ B • (g B).toLp _⟫ =
      ∑ A ∈ s, ψ A * φ A * ∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P := by
  have hh : ∀ i, MemLp (ξ i) 2 P := fun i => by
    have e : chaosMonomial ξ {i} = ξ i := by funext η; simp [chaosMonomial]
    exact e ▸ h {i}
  have gg : ∀ i, MemLp (ξ' i) 2 P := fun i => by
    have e : chaosMonomial ξ' {i} = ξ' i := by funext η; simp [chaosMonomial]
    exact e ▸ g {i}
  rw [sum_inner]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem A hA]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_L2,
      (PC1_1 P ξ ξ' hi hh gg h₀ h₀' A A).2.2, ite_eq_left rfl, mul_assoc]
  · intro B _ hn
    rw [real_inner_smul_left, real_inner_smul_right, inner_L2,
      (PC1_1 P ξ ξ' hi hh gg h₀ h₀' A B).2.2, ite_eq_right (Ne.symm hn), mul_zero, mul_zero]

omit [IsProbabilityMeasure P] in
theorem dup_indep (hi : iIndepFun ξ P) : iIndepFun (fun i η => (ξ i η, ξ i η)) P :=
  hi.comp (fun _ x => (x,x)) (fun _ => measurable_id.prodMk measurable_id)

theorem energy (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P) (ψ : Finset ι → ℝ) (s : Finset (Finset ι)) :
    ‖∑ A ∈ s, ψ A • (h A).toLp _‖ ^ 2 =
      ∑ A ∈ s, ψ A ^ 2 * ∏ i ∈ A, ∫ η, ξ i η ^ 2 ∂P := by
  simpa only [real_inner_self_eq_norm_sq, sq] using pair_sum (dup_indep hi) h₀ h₀ h h ψ ψ s

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
