module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_2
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

theorem group_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : Finset ι → E} {x : E} {g : ℕ → E} (h : HasSum f x)
    (hg : ∀ k, HasSum (fun A : Finset ι => if A.card = k then f A else 0) (g k)) :
    HasSum g x := by
  refine (h.tsum_fiberwise Finset.card).congr_fun fun k => ?_
  rw [tsum_subtype]
  simpa [Set.indicator] using (hg k).tsum_eq.symm

omit [IsProbabilityMeasure P] in
theorem add_exp (hx : HasPolynomialChaos P ξ ψ X) (hy : HasPolynomialChaos P ξ φ Y) :
    HasPolynomialChaos P ξ (ψ + φ) (X + Y) := by
  obtain ⟨hX,h,s⟩ := hx
  obtain ⟨hY,_,t⟩ := hy
  refine ⟨hX.add hY,h,?_⟩
  rw [MemLp.toLp_add]
  simpa only [Pi.add_apply, add_smul] using s.add t

theorem fin_exp {α : Type*} {Y : α → Ω → ℝ} {φ : α → Finset ι → ℝ}
    (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P)
    (hy : ∀ i, HasPolynomialChaos P ξ (φ i) (Y i)) (s : Finset α) :
    HasPolynomialChaos P ξ (fun A => ∑ i ∈ s, φ i A) (fun η => ∑ i ∈ s, Y i η) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨memLp_const (0 : ℝ), h, ?_⟩
    have hz : (memLp_const (μ := P) (p := 2) (0 : ℝ)).toLp _ = 0 := MemLp.toLp_zero _
    simp only [zero_smul, hz, hasSum_zero]
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact add_exp (hy i) ih

theorem constant_exp (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P) (c : ℝ) :
    HasPolynomialChaos P ξ (fun A => if A = ∅ then c else 0) (fun _ => c) := by
  have hc : MemLp (fun _ => c) 2 P := memLp_const _
  refine ⟨hc,h,(hasSum_ite_eq (∅ : Finset ι) (hc.toLp _)).congr_fun ?_⟩
  intro A
  by_cases he : A = ∅
  · subst A
    simp only [ite_true]
    apply Lp.ext
    filter_upwards [hc.coeFn_toLp, Lp.coeFn_smul c ((h ∅).toLp _),
      (h ∅).coeFn_toLp] with η hc' he' ha
    rw [he', Pi.smul_apply, ha, hc']
    simp [chaosMonomial]
  · simp [he]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
