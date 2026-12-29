module

public import DirectedPolymer.EnvironmentTilts.Proofs.Products
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace DirectedPolymer.Internal.EnvironmentTilts
public section

theorem exponential_sum_normalization {ι Ω : Type*} [MeasurableSpace Ω]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)) :
    Integrable (fun z => Real.exp (∑ j ∈ A, t j * ω j z)) P ∧
    (∫ z, Real.exp (∑ j ∈ A, t j * ω j z) ∂P) =
      Real.exp (∑ j ∈ A, cgf id (ν j) (t j)) := by
  simpa only [sub_zero, Real.exp_sum] using
    independent_exponential_product ν A t (fun _ => 0) hExp P ω hIndep hLaw

theorem density_normalization : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  Integrable (fun η => finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) P ∧
  (∫ η, finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η) ∂P) = 1
) := by
  intro ι Ω _ ν _ A t hExp P _ ω hIndep hLaw
  simpa only [finiteEnvironmentTiltDensity, sub_self, Finset.sum_const_zero, Real.exp_zero] using
    independent_exponential_product ν A t (fun j => cgf id (ν j) (t j)) hExp P ω hIndep hLaw

theorem tilted_measure : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  Integrable (fun η => Real.exp (∑ j ∈ A, t j * ω j η)) P ∧
  IsProbabilityMeasure (P.tilted (fun η => ∑ j ∈ A, t j * ω j η)) ∧
  P.tilted (fun η => ∑ j ∈ A, t j * ω j η) =
    P.withDensity (fun η => ENNReal.ofReal (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)))
) := by
  intro ι Ω _ ν _ A t hExp P _ ω hIndep hLaw
  have h := exponential_sum_normalization ν A t hExp P ω hIndep hLaw
  refine ⟨h.1, isProbabilityMeasure_tilted h.1, ?_⟩
  unfold Measure.tilted
  rw [h.2]
  congr 1
  funext z
  rw [density_eq_exp_sum, Finset.sum_sub_distrib, Real.exp_sub]

theorem density_moments : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  ∀ (q : ℝ)
    (hqExp : ∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp ((q * t j) * x)) (ν j)),
  Integrable (fun η => Real.rpow (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) q) P ∧
  (∫ η, Real.rpow (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) q ∂P) =
    Real.exp (∑ j ∈ A, (cgf id (ν j) (q * t j) - q * cgf id (ν j) (t j)))
) := by
  intro ι Ω _ ν _ A t hExp P _ ω hIndep hLaw q hqExp
  have heq : (fun z => Real.rpow (finiteEnvironmentTiltDensity ν A t hExp
      (fun j => ω j z)) q) =
      fun z => ∏ j ∈ A, Real.exp ((q * t j) * ω j z - q * cgf id (ν j) (t j)) := by
    funext z
    rw [density_eq_exp_sum, Real.rpow_eq_pow, ← Real.exp_mul, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact independent_exponential_product ν A (fun j => q * t j)
    (fun j => q * cgf id (ν j) (t j)) hqExp P ω hIndep hLaw

end
end DirectedPolymer.Internal.EnvironmentTilts
