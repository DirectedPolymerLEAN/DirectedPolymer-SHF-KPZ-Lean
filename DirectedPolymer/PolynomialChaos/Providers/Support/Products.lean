module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Proofs
public section

variable {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ ξ' : ι → Ω → ℝ}
  {ψ φ : Finset ι → ℝ} {X Y : Ω → ℝ}

theorem prod_int (hi : iIndepFun ξ P) (h : ∀ i, Integrable (ξ i) P) (A : Finset ι) :
    Integrable (chaosMonomial ξ A) P ∧
    (∫ η, chaosMonomial ξ A η ∂P) = ∏ i ∈ A, ∫ η, ξ i η ∂P := by
  induction A using Finset.induction_on with
  | empty => unfold chaosMonomial; simp
  | @insert i A hn ih =>
    have he : chaosMonomial ξ (insert i A) = ξ i * chaosMonomial ξ A := by
      funext η
      simp only [chaosMonomial, Finset.prod_insert hn, Pi.mul_apply]
    have hd : IndepFun (ξ i) (chaosMonomial ξ A) P := by
      have hi' := hi.indepFun_finsetProd_of_notMem₀ (fun j => (h j).aemeasurable) hn
      simpa only [show chaosMonomial ξ A = ∏ j ∈ A, ξ j from by
        funext η; simp [chaosMonomial, Finset.prod_apply]] using hi'.symm
    rw [he, Finset.prod_insert hn]
    refine ⟨hd.integrable_mul (h i) ih.1, ?_⟩
    simpa only [Pi.mul_apply, ih.2] using hd.integral_mul_eq_mul_integral
      (h i).aestronglyMeasurable ih.1.aestronglyMeasurable

theorem mono_mem (hi : iIndepFun ξ P) (h : ∀ i, MemLp (ξ i) 2 P) (A : Finset ι) :
    MemLp (chaosMonomial ξ A) 2 P := by
  have hi' : iIndepFun (fun i η => (ξ i η) ^ 2) P :=
    hi.comp (fun _ x => x ^ 2) (fun _ => by fun_prop)
  have h' := (prod_int hi' (fun i => (h i).integrable_sq) A).1
  refine (memLp_two_iff_integrable_sq (A.aestronglyMeasurable_fun_prod
    (f := ξ) (fun i _ => (h i).aestronglyMeasurable))).mpr ?_
  unfold chaosMonomial at h'
  simpa only [← Finset.prod_pow] using h'

theorem factor_pair (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
    (h : ∀ i, MemLp (ξ i) 2 P) (h' : ∀ i, MemLp (ξ' i) 2 P) (A B : Finset ι) :
    (∫ η, chaosMonomial ξ A η * chaosMonomial ξ' B η ∂P) =
      ∏ i ∈ A ∪ B, ∫ η,
        (if i ∈ A then ξ i η else 1) * (if i ∈ B then ξ' i η else 1) ∂P := by
  let f := fun i (z : ℝ × ℝ) => (if i ∈ A then z.1 else 1) * (if i ∈ B then z.2 else 1)
  have hi' := hi.comp f (fun i => by
    unfold f
    split_ifs <;> fun_prop)
  have hh := prod_int hi' (fun i => by
    simp only [f, Function.comp_def]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
      simp [ha,hb,(h i).integrable_mul (h' i),(h i).integrable (by norm_num),
        (h' i).integrable (by norm_num), ← Pi.mul_def]) (A ∪ B)
  simpa only [chaosMonomial, Function.comp_apply, f, Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    using hh.2

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
