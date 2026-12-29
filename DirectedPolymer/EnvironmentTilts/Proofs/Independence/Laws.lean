module

public import DirectedPolymer.EnvironmentTilts.Proofs.Independence.Cylinders
import Mathlib.Tactic

/-! Coordinate laws and full-family independence after a finite environmental
tilt. Measurable versions are chosen separately for each coordinate. Only the
finite selected set requires a common full-measure event, so the index set can
be arbitrary. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer.Internal.EnvironmentTilts
public section

lemma measurable_finite_tilt_laws {ι Ω : Type*} [MeasurableSpace Ω]
    (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ι → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)) :
    iIndepFun ω (P.tilted (fun η => ∑ j ∈ A, t j * ω j η)) ∧
    ∀ j, IdentDistrib (ω j) id (P.tilted (fun η => ∑ j ∈ A, t j * ω j η))
      (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j) := by
  classical
  let Q := P.tilted (fun η => ∑ j ∈ A, t j * ω j η)
  let ρ (j : ι) := if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j
  have hpre (j : ι) (s : Set ℝ) (hs : MeasurableSet s) : Q (ω j ⁻¹' s) = ρ j s := by
    have h := finite_tilt_cylinder_probability ν A t hExp P ω hm hIndep hLaw {j}
      (fun _ => s) (fun _ _ => hs)
    simpa only [Finset.set_biInter_singleton, Finset.prod_singleton] using h
  have hdist (j : ι) : IdentDistrib (ω j) id Q (ρ j) := by
    refine ⟨(hm j).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    ext s hs
    rw [Measure.map_apply (hm j) hs]
    exact hpre j s hs
  refine ⟨?_, hdist⟩
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro B s hs
  have h := finite_tilt_cylinder_probability ν A t hExp P ω hm hIndep hLaw B s hs
  change Q (⋂ j ∈ B, ω j ⁻¹' s j) = _ at h
  rw [h]
  exact Finset.prod_congr rfl (fun j hj => (hpre j (s j) (hs j hj)).symm)

lemma coordinate_laws : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  iIndepFun ω (P.tilted (fun η => ∑ j ∈ A, t j * ω j η)) ∧
  ∀ j, IdentDistrib (ω j) id (P.tilted (fun η => ∑ j ∈ A, t j * ω j η))
    (if j ∈ A then (ν j).tilted (fun x : ℝ => t j * x) else ν j)
) := by
  intro ι Ω instΩ ν instν A t hExp P instP ω hIndep hLaw
  let f (j : ι) := (hLaw j).aemeasurable_fst.mk (ω j)
  have heq (j : ι) : ω j =ᵐ[P] f j := (hLaw j).aemeasurable_fst.ae_eq_mk
  have hm (j : ι) : Measurable (f j) := (hLaw j).aemeasurable_fst.measurable_mk
  have hI : iIndepFun f P := (iIndepFun_congr heq).mp hIndep
  have hL (j : ι) : IdentDistrib (f j) id P (ν j) :=
    ((IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (heq j)).symm).trans (hLaw j)
  have hA : ∀ᵐ η ∂P, ∀ j ∈ A, ω j η = f j η :=
    (ae_ball_iff A.countable_toSet).mpr (fun j _ => heq j)
  have hsum : (fun η => ∑ j ∈ A, t j * ω j η) =ᵐ[P] (fun η => ∑ j ∈ A, t j * f j η) := by
    filter_upwards [hA] with η hη
    exact Finset.sum_congr rfl (fun j hj => congrArg (t j * ·) (hη j hj))
  have hQ : P.tilted (fun η => ∑ j ∈ A, t j * ω j η) =
      P.tilted (fun η => ∑ j ∈ A, t j * f j η) := tilted_congr hsum
  rw [hQ]
  have hAC := tilted_absolutelyContinuous P (fun η => ∑ j ∈ A, t j * f j η)
  have heqQ (j : ι) : ω j =ᵐ[P.tilted (fun η => ∑ j ∈ A, t j * f j η)] f j :=
    (heq j).filter_mono hAC.ae_le
  have h := measurable_finite_tilt_laws ν A t hExp P f hm hI hL
  refine ⟨(iIndepFun_congr heqQ).mpr h.1, ?_⟩
  intro j
  exact (IdentDistrib.of_ae_eq ((hLaw j).aemeasurable_fst.mono_ac hAC) (heqQ j)).trans (h.2 j)

end
end DirectedPolymer.Internal.EnvironmentTilts
