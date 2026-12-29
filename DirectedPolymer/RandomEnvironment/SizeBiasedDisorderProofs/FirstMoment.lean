module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPlaneFirstMoment
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
public section

/-- The existing first-moment identity extends from measurable fields to their
almost-everywhere measurable versions. The version argument is adapted from
`DirectedPolymer.Internal.FreeEnergy.exists_measurable_iid_version`. -/
theorem partitionFunction_properties {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) :
    let W : Ω → ℝ≥0∞ := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m N hmN x
    AEMeasurable W P ∧ (∫⁻ η, W η ∂P) = 1 ∧ ∀ᵐ η ∂P, W η < ⊤ := by
  let f (j : ℕ+ × LatticeSite d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have heq (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] f j :=
    (hLaw j).aemeasurable_fst.ae_eq_mk
  have hMeas (j : ℕ+ × LatticeSite d) : Measurable (f j) :=
    (hLaw j).aemeasurable_fst.measurable_mk
  have hI : iIndepFun f P := (iIndepFun_congr heq).mp hIndep
  have hL (j : ℕ+ × LatticeSite d) : IdentDistrib (f j) id P ν :=
    ((IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (heq j)).symm).trans (hLaw j)
  have hcommon : ∀ᵐ η ∂P, ∀ j, ω j η = f j η := ae_all_iff.mpr heq
  have hW : (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m N hmN x) =ᵐ[P]
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => f j η) m N hmN x) := by
    filter_upwards [hcommon] with η hη
    exact congrArg (fun g => normalizedPointToPlanePartitionFunction p ν β hExp
      g m N hmN x) (funext hη)
  have hfirst := DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment
    p ν β hExp P f hMeas hI hL m N hmN x
  refine ⟨hfirst.1.aemeasurable.congr hW.symm, ?_, ?_⟩
  · exact (lintegral_congr_ae hW).trans hfirst.2.1
  · filter_upwards [hW, hfirst.2.2] with η hη hfin
    rw [hη]
    exact lt_top_iff_ne_top.mpr hfin

/-- An extended nonnegative density with mean one defines a probability law. -/
theorem probability_withDensity {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ≥0∞) (hMean : (∫⁻ η, D η ∂P) = 1) :
    IsProbabilityMeasure (P.withDensity D) := by
  constructor
  rw [withDensity_apply D MeasurableSet.univ, Measure.restrict_univ, hMean]

end
end DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
