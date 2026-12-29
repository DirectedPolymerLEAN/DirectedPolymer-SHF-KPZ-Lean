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

variable [DecidableEq ι]

theorem single_exp (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
    (c : ℝ) (S : Finset ι) :
    HasPolynomialChaos P ξ (fun A => if A ⊆ S then c else 0)
      (fun η => c * ∏ i ∈ S, (1 + ξ i η)) := by
  have h := mono_mem hi h₂
  let ψ := fun A : Finset ι => if A ⊆ S then c else 0
  let f := fun A => ψ A • (h A).toLp _
  have hs : HasSum f (∑ A ∈ S.powerset, f A) := by
    refine hasSum_sum_of_ne_finset_zero fun A hA => ?_
    simp [f,ψ,Finset.mem_powerset.mpr.mt hA]
  have hx : HasPolynomialChaos P ξ ψ (⇑(∑ A ∈ S.powerset, f A)) :=
    ⟨Lp.memLp _,h,by rw [Lp.toLp_coeFn]; exact hs⟩
  refine ae_exp hx ?_
  have he (A) : ⇑(f A) =ᵐ[P] fun η => ψ A * chaosMonomial ξ A η := by
    filter_upwards [Lp.coeFn_smul (ψ A) ((h A).toLp _), (h A).coeFn_toLp] with η h1 h2
    simp only [f,h1,Pi.smul_apply,h2,smul_eq_mul]
  filter_upwards [coe_series_sum S.powerset f _ he] with η hh
  rw [hh, Finset.prod_one_add (f := fun i => ξ i η), Finset.mul_sum]
  exact Finset.sum_congr rfl fun A hA => by simp [ψ,Finset.mem_powerset.mp hA,chaosMonomial]

theorem single_pair (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
    (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (c b : ℝ) (S T : Finset ι) :
    (∫ η, (c * ∏ i ∈ S, (1 + ξ i η)) * (b * ∏ i ∈ T, (1 + ξ i η)) ∂P) =
      c * b * ∏ i ∈ S ∩ T, (1 + ∫ η, (ξ i η) ^ 2 ∂P) := by
  have hs := pair_limit (dup_indep hi) h₀ h₀ (single_exp hi h₂ c S) (single_exp hi h₂ b T)
  rw [← hs.tsum_eq, tsum_eq_sum (s := (S ∩ T).powerset), Finset.prod_one_add
    (f := fun i => ∫ η, (ξ i η) ^ 2 ∂P), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨h1,h2⟩ := Finset.subset_inter_iff.mp (Finset.mem_powerset.mp hA)
    simp only [h1,h2,ite_true,sq]
  · intro A hA
    simp only [Finset.mem_powerset,Finset.subset_inter_iff] at hA
    by_cases h1 : A ⊆ S
    · simp [not_and.mp hA h1]
    · simp [h1]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
