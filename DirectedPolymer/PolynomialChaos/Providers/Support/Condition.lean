module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_1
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
theorem field_indep {ℱ : ι → MeasurableSpace Ω} (hi : iIndep ℱ P)
    (hm : ∀ i, Measurable[ℱ i] (ξ i)) : iIndepFun ξ P := by
  apply (iIndepFun_iff_iIndep _ ξ P).mpr
  apply (iIndep_iff _ P).mpr
  intro s f h
  exact (iIndep_iff _ P).mp hi s (fun i hi => (hm i).comap_le _ (h i hi))

theorem cond_mono {ℱ : ι → MeasurableSpace Ω} (hle : ∀ i, ℱ i ≤ ‹MeasurableSpace Ω›)
    (hi : iIndep ℱ P) (hm : ∀ i, Measurable[ℱ i] (ξ i))
    (h₂ : ∀ i, MemLp (ξ i) 2 P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (J : Set ι) (A : Finset ι) :
    P[chaosMonomial ξ A | ⨆ i ∈ J, ℱ i] =ᵐ[P]
      if (↑A : Set ι) ⊆ J then chaosMonomial ξ A else 0 := by
  let F := fun K : Set ι => ⨆ i ∈ K, ℱ i
  have hl (K) : F K ≤ ‹MeasurableSpace Ω› := iSup₂_le fun i _ => hle i
  have meas (K : Set ι) (B : Finset ι) (hb : (↑B : Set ι) ⊆ K) :
      StronglyMeasurable[F K] (chaosMonomial ξ B) := by
    exact (B.measurable_fun_prod (f := ξ) fun i hi =>
      (hm i).mono (le_iSup₂_of_le i (hb hi) le_rfl) le_rfl).stronglyMeasurable
  have hprod := prod_int (field_indep hi hm) (fun i => (h₂ i).integrable (by norm_num))
  split
  next ha => rw [condExp_of_stronglyMeasurable (hl J) (meas J A ha) (hprod A).1]
  next ha =>
    let B := A.filter (fun i => i ∈ J)
    let C := A.filter (fun i => i ∉ J)
    have hB := meas J B (fun i hi => (Finset.mem_filter.mp hi).2)
    have hC := meas Jᶜ C (fun i hi => (Finset.mem_filter.mp hi).2)
    have he : chaosMonomial ξ A = chaosMonomial ξ B * chaosMonomial ξ C := by
      funext η
      exact (Finset.prod_filter_mul_prod_filter_not A (fun i => i ∈ J) (fun i => ξ i η)).symm
    have hz : (∫ η, chaosMonomial ξ C η ∂P) = 0 := by
      obtain ⟨i,ha',hj⟩ := Set.not_subset.mp ha
      rw [(hprod C).2]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨ha',hj⟩) (h₀ i)
    have he' := condExp_indep_eq (hl Jᶜ) (hl J) hC
      (indep_iSup_of_disjoint hle hi disjoint_compl_left)
    rw [hz] at he'
    rw [he]
    refine (condExp_mul_of_stronglyMeasurable_left hB (he ▸ (hprod A).1) (hprod C).1).trans ?_
    filter_upwards [he'] with η hη
    simp [hη]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
