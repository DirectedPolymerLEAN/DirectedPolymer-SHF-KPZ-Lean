module

public import DirectedPolymer.EnvironmentTilts.Proofs.Independence.ScalarFactors
import Mathlib.Tactic

/-! Finite cylinder probabilities under the normalized finite environmental tilt.
Only the union of the selected coordinates and the tested cylinder is involved. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.EnvironmentTilts
public section

lemma cylinder_density_as_product {ι Ω : Type*} [MeasurableSpace Ω]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (B : Finset ι) (s : ι → Set ℝ) (ω : ι → Ω → ℝ) (η : Ω) :
    (⋂ j ∈ B, ω j ⁻¹' s j).indicator
      (fun z => ENNReal.ofReal (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j z))) η =
      ∏ j ∈ A ∪ B, cylinderFactor ν A t B s j (ω j η) := by
  classical
  let E : Set Ω := ⋂ j ∈ B, ω j ⁻¹' s j
  have hE : η ∈ E ↔ ∀ j ∈ B, ω j η ∈ s j := by
    simp only [E, Set.mem_iInter, Set.mem_preimage]
  by_cases hη : η ∈ E
  · have hall := hE.mp hη
    have hprod : (∏ j ∈ A ∪ B, cylinderFactor ν A t B s j (ω j η)) =
        ∏ j ∈ A, ENNReal.ofReal (Real.exp (t j * ω j η - cgf id (ν j) (t j))) := by
      calc
        _ = ∏ j ∈ A ∪ B, selectedDensityFactor ν A t j (ω j η) := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases hj : j ∈ B
          · simp only [cylinderFactor, ite_eq_left hj, Set.indicator_of_mem (hall j hj), mul_one]
          · simp only [cylinderFactor, ite_eq_right hj, mul_one]
        _ = ∏ j ∈ A, selectedDensityFactor ν A t j (ω j η) :=
          (Finset.prod_subset Finset.subset_union_left (fun j _ hj => by
            simp only [selectedDensityFactor, ite_eq_right hj])).symm
        _ = _ := Finset.prod_congr rfl (fun j hj => by
          simp only [selectedDensityFactor, ite_eq_left hj])
    have hdensity : ENNReal.ofReal (finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j η)) =
        ∏ j ∈ A, ENNReal.ofReal (Real.exp (t j * ω j η - cgf id (ν j) (t j))) :=
      ENNReal.ofReal_prod_of_nonneg (fun j _ => Real.exp_nonneg _)
    rw [Set.indicator_of_mem hη, hdensity, hprod]
  · have hbad : ¬ ∀ j ∈ B, ω j η ∈ s j := fun h => hη (hE.mpr h)
    push Not at hbad
    obtain ⟨j, hjB, hjS⟩ := hbad
    have hzero : cylinderFactor ν A t B s j (ω j η) = 0 := by
      simp only [cylinderFactor, ite_eq_left hjB, Set.indicator_of_notMem hjS, mul_zero]
    rw [Set.indicator_of_notMem hη]
    exact (Finset.prod_eq_zero (Finset.mem_union_right A hjB) hzero).symm

lemma finite_tilt_cylinder_probability {ι Ω : Type*} [MeasurableSpace Ω]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ι → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j))
    (B : Finset ι) (s : ι → Set ℝ) (hs : ∀ j ∈ B, MeasurableSet (s j)) :
    (P.tilted (fun η => ∑ j ∈ A, t j * ω j η)) (⋂ j ∈ B, ω j ⁻¹' s j) =
      ∏ j ∈ B, (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j) (s j) := by
  classical
  have hE : MeasurableSet (⋂ j ∈ B, ω j ⁻¹' s j) :=
    Finset.measurableSet_biInter B (fun j hj => (hs j hj).preimage (hm j))
  have hQ := (tilted_measure ν A t hExp P ω hIndep hLaw).2.2
  rw [hQ, withDensity_apply _ hE, ← lintegral_indicator hE]
  simp_rw [cylinder_density_as_product ν A t hExp B s ω]
  let X (j : ι) (η : Ω) := cylinderFactor ν A t B s j (ω j η)
  have hXmeas (j : ι) : Measurable (X j) :=
    (measurable_cylinderFactor ν A t B s hs j).comp (hm j)
  have hXI : iIndepFun X P := hIndep.comp (cylinderFactor ν A t B s)
    (measurable_cylinderFactor ν A t B s hs)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (A ∪ B) X hXI hXmeas]
  have hscalar (j : ι) : (∫⁻ η, X j η ∂P) =
      if j ∈ B then
        (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j) (s j)
      else 1 := by
    have hd := ((hLaw j).comp (measurable_cylinderFactor ν A t B s hs j)).lintegral_eq
    have heq : (∫⁻ η, X j η ∂P) = ∫⁻ x, cylinderFactor ν A t B s j x ∂(ν j) := by
      simpa only [X, Function.comp_apply, id_eq] using hd
    rw [heq]
    exact lintegral_cylinderFactor ν A t hExp B s hs j
  simp_rw [hscalar]
  calc
    (∏ j ∈ A ∪ B, if j ∈ B then
      (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j) (s j) else 1) =
      ∏ j ∈ B, if j ∈ B then
        (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j) (s j) else 1 :=
      (Finset.prod_subset Finset.subset_union_right (fun j _ hj => ite_eq_right hj)).symm
    _ = _ := Finset.prod_congr rfl (fun j hj => ite_eq_left hj)

end
end DirectedPolymer.Internal.EnvironmentTilts
