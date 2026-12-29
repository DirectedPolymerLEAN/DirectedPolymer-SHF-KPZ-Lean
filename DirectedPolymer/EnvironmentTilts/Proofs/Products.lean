module

public import DirectedPolymer.RandomEnvironment.FiniteEnvironmentTiltDensity
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Finite independent exponential products. The one-site calculation follows the
earlier full-path overlap proof in `LowTemperature/SingleSiteTilt.lean`
and Mathlib's cumulant generating function results.
The arbitrary finite set, different coordinate laws, signed parameters and real
density powers are handled here without a countable-product measure assumption.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.EnvironmentTilts
public section

theorem integrable_independent_finset_product {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hI : iIndepFun X P) (hm : ∀ j, AEStronglyMeasurable (X j) P)
    (A : Finset ι) (hi : ∀ j ∈ A, Integrable (X j) P) :
    Integrable (fun z => ∏ j ∈ A, X j z) P := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using integrable_const (1 : ℝ)
  | @insert j A hj ih =>
    simp only [Finset.prod_insert hj]
    have hja := (hI.indepFun_finsetProd_of_notMem₀ (fun i => (hm i).aemeasurable) hj).symm
    have hprefix : Integrable (∏ i ∈ A, X i) P := by
      convert ih (fun i hiA => hi i (Finset.mem_insert_of_mem hiA)) using 1
      ext z
      simp only [Finset.prod_apply]
    have hprod := hja.integrable_mul (hi j (Finset.mem_insert_self j A))
      hprefix
    convert hprod using 1
    ext z
    simp only [Pi.mul_apply, Finset.prod_apply]

theorem integral_independent_finset_product {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ)
    (hI : iIndepFun X P) (hm : ∀ j, AEStronglyMeasurable (X j) P)
    (A : Finset ι) :
    (∫ z, ∏ j ∈ A, X j z ∂P) = ∏ j ∈ A, ∫ z, X j z ∂P := by
  have h := (hI.restrict A).integral_fun_prod_eq_prod_integral (fun j => hm j.val)
  simp only [Finset.restrict] at h
  calc
    (∫ z, ∏ j ∈ A, X j z ∂P) = ∫ z, ∏ j : A, X j.val z ∂P := by
      congr 1
      funext z
      exact (Finset.prod_coe_sort A (fun j => X j z)).symm
    _ = ∏ j : A, ∫ z, X j.val z ∂P := h
    _ = ∏ j ∈ A, ∫ z, X j z ∂P := Finset.prod_coe_sort A (fun j => ∫ z, X j z ∂P)

theorem independent_exponential_product {ι Ω : Type*} [MeasurableSpace Ω]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (s c : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (s j * x)) (ν j))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)) :
    Integrable (fun z => ∏ j ∈ A, Real.exp (s j * ω j z - c j)) P ∧
    (∫ z, ∏ j ∈ A, Real.exp (s j * ω j z - c j) ∂P) =
      Real.exp (∑ j ∈ A, (cgf id (ν j) (s j) - c j)) := by
  let X (j : ι) (z : Ω) := Real.exp (s j * ω j z - c j)
  have hscalar (j : ι) : Measurable (fun x : ℝ => Real.exp (s j * x - c j)) := by fun_prop
  have hdist (j : ι) := (hLaw j).comp (hscalar j)
  have hm (j : ι) : AEStronglyMeasurable (X j) P := (hdist j).aemeasurable_fst.aestronglyMeasurable
  have hI : iIndepFun X P := hIndep.comp (fun j x => Real.exp (s j * x - c j)) hscalar
  have hi (j : ι) (hj : j ∈ A) : Integrable (X j) P := by
    apply (hdist j).integrable_iff.mpr
    simpa only [Function.comp_id, Real.exp_sub] using (hExp j hj).div_const (Real.exp (c j))
  refine ⟨integrable_independent_finset_product P X hI hm A hi, ?_⟩
  rw [integral_independent_finset_product P X hI hm A]
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  calc
    (∫ z, X j z ∂P) = ∫ x : ℝ, Real.exp (s j * x - c j) ∂(ν j) := by
      simpa only [X, Function.comp_apply, id_eq] using (hdist j).integral_eq
    _ = Real.exp (cgf id (ν j) (s j) - c j) := by
      simp only [Real.exp_sub, integral_div]
      change mgf id (ν j) (s j) / Real.exp (c j) = _
      rw [exp_cgf (X := id) (hExp j hj)]

theorem density_eq_exp_sum {ι : Type*}
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (η : ι → ℝ) :
    finiteEnvironmentTiltDensity ν A t hExp η =
      Real.exp (∑ j ∈ A, (t j * η j - cgf id (ν j) (t j))) := by
  exact (Real.exp_sum A _).symm

theorem density_pos {ι : Type*}
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (η : ι → ℝ) : 0 < finiteEnvironmentTiltDensity ν A t hExp η := by
  rw [density_eq_exp_sum]
  exact Real.exp_pos _

end
end DirectedPolymer.Internal.EnvironmentTilts
