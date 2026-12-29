module

public import DirectedPolymer.EnvironmentTilts.Proofs.Normalization
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Scalar factors for a finite environmental tilt and finite cylinder events.
These are literal normalized positive exponential factors on selected coordinates;
unselected coordinates retain factor one. No product over the whole index set is used. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.EnvironmentTilts
@[expose] public section

noncomputable def selectedDensityFactor {ι : Type*} (ν : ι → Measure ℝ)
    (A : Finset ι) (t : ι → ℝ) (j : ι) (x : ℝ) : ℝ≥0∞ :=
  if j ∈ A then ENNReal.ofReal (Real.exp (t j * x - cgf id (ν j) (t j))) else 1

noncomputable def cylinderFactor {ι : Type*} (ν : ι → Measure ℝ)
    (A : Finset ι) (t : ι → ℝ) (B : Finset ι) (s : ι → Set ℝ)
    (j : ι) (x : ℝ) : ℝ≥0∞ :=
  selectedDensityFactor ν A t j x * (if j ∈ B then (s j).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) x else 1)

lemma measurable_selectedDensityFactor {ι : Type*} (ν : ι → Measure ℝ)
    (A : Finset ι) (t : ι → ℝ) (j : ι) : Measurable (selectedDensityFactor ν A t j) := by
  classical
  change Measurable (fun x : ℝ => if j ∈ A then ENNReal.ofReal
    (Real.exp (t j * x - cgf id (ν j) (t j))) else 1)
  by_cases hj : j ∈ A
  · simp only [ite_eq_left hj]
    fun_prop
  · simp only [ite_eq_right hj]
    exact measurable_const

lemma measurable_cylinderFactor {ι : Type*} (ν : ι → Measure ℝ)
    (A : Finset ι) (t : ι → ℝ) (B : Finset ι) (s : ι → Set ℝ)
    (hs : ∀ j ∈ B, MeasurableSet (s j)) (j : ι) :
    Measurable (cylinderFactor ν A t B s j) := by
  classical
  by_cases hj : j ∈ B
  · exact (measurable_selectedDensityFactor ν A t j).mul
      (by simpa only [ite_eq_left hj] using (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞))).indicator (hs j hj))
  · exact (measurable_selectedDensityFactor ν A t j).mul
      (by simpa only [ite_eq_right hj] using (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞))))

lemma lintegral_selectedDensityFactor {ι : Type*}
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j)) (j : ι) :
    (∫⁻ x, selectedDensityFactor ν A t j x ∂(ν j)) = 1 := by
  classical
  by_cases hj : j ∈ A
  · have : IsProbabilityMeasure ((ν j).tilted (fun x : ℝ => t j * x)) :=
      isProbabilityMeasure_tilted (hExp j hj)
    have h := tilted_mul_apply_cgf (μ := ν j) (X := id) (t := t j) Set.univ (hExp j hj)
    simpa only [selectedDensityFactor, ite_eq_left hj, id_eq, measure_univ,
      Measure.restrict_univ] using h.symm
  · simp only [selectedDensityFactor, ite_eq_right hj, lintegral_const, measure_univ, mul_one]

lemma lintegral_cylinderFactor {ι : Type*}
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (B : Finset ι) (s : ι → Set ℝ) (hs : ∀ j ∈ B, MeasurableSet (s j)) (j : ι) :
    (∫⁻ x, cylinderFactor ν A t B s j x ∂(ν j)) =
      if j ∈ B then
        (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j) (s j)
      else 1 := by
  classical
  by_cases hjB : j ∈ B
  · rw [ite_eq_left hjB]
    by_cases hjA : j ∈ A
    · rw [ite_eq_left hjA]
      have heq : cylinderFactor ν A t B s j =
          (s j).indicator (fun x => ENNReal.ofReal (Real.exp (t j * x - cgf id (ν j) (t j)))) := by
        funext x
        by_cases hx : x ∈ s j
        · simp only [cylinderFactor, selectedDensityFactor, ite_eq_left hjA, ite_eq_left hjB,
            Set.indicator_of_mem hx, mul_one]
        · simp only [cylinderFactor, ite_eq_left hjB, Set.indicator_of_notMem hx, mul_zero]
      rw [heq, lintegral_indicator (hs j hjB)]
      exact (tilted_mul_apply_cgf (μ := ν j) (X := id) (t := t j) (s j) (hExp j hjA)).symm
    · rw [ite_eq_right hjA]
      simp only [cylinderFactor, selectedDensityFactor, ite_eq_right hjA, ite_eq_left hjB, one_mul]
      rw [lintegral_indicator (hs j hjB), setLIntegral_const, one_mul]
  · rw [ite_eq_right hjB]
    simp only [cylinderFactor, ite_eq_right hjB, mul_one]
    exact lintegral_selectedDensityFactor ν A t hExp j

end
end DirectedPolymer.Internal.EnvironmentTilts
