/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.PolymerMomentComparison.FieldMoments.
Original source fingerprint: 674eb8dad52ddc72e579dc17a37a4af86d6f22cb263556586004b5ab07a1f659.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.PolymerMomentComparison.ScalarMoments
public import Mathlib.Probability.IdentDistrib

/-! Transfer the normalized first and second moments to one actual disorder
coordinate. Identical distribution supplies the required AE measurability. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
public section

theorem weight_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) (X : Ω → ℝ) (hLaw : IdentDistrib X id P ν) :
    IdentDistrib (fun z => normalizedDisorderWeight ν β hExp (X z))
      (normalizedDisorderWeight ν β hExp) P ν :=
  hLaw.comp (measurable_weight ν β hExp)

theorem field_weight_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) (X : Ω → ℝ) (hLaw : IdentDistrib X id P ν) :
    AEMeasurable (fun z => normalizedDisorderWeight ν β hExp (X z)) P :=
  (weight_identDistrib ν β hExp P X hLaw).aemeasurable_fst

theorem field_weight_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) (X : Ω → ℝ) (hLaw : IdentDistrib X id P ν) :
    Integrable (fun z => normalizedDisorderWeight ν β hExp (X z)) P :=
  (weight_identDistrib ν β hExp P X hLaw).integrable_iff.mpr
    (normalizedDisorderWeight_spec ν β hExp).2.1

theorem field_weight_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) (X : Ω → ℝ) (hLaw : IdentDistrib X id P ν) :
    (∫ z, normalizedDisorderWeight ν β hExp (X z) ∂P) = 1 :=
  (weight_identDistrib ν β hExp P X hLaw).integral_eq.trans
    (normalizedDisorderWeight_spec ν β hExp).2.2

theorem field_weight_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞)
    (P : Measure Ω) (X : Ω → ℝ) (hLaw : IdentDistrib X id P ν) :
    Integrable (fun z => normalizedDisorderWeight ν β hExp (X z) ^ 2) P :=
  ((weight_identDistrib ν β hExp P X hLaw).comp
    (measurable_id.pow_const 2)).integrable_iff.mpr
    (weight_memLp_two ν β hExp hχ).integrable_sq

theorem field_weight_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞)
    (P : Measure Ω) (X : Ω → ℝ) (hLaw : IdentDistrib X id P ν) :
    (∫ z, normalizedDisorderWeight ν β hExp (X z) ^ 2 ∂P) =
      1 + (normalizedDisorderWeightVariance ν β hExp).toReal :=
  ((weight_identDistrib ν β hExp P X hLaw).comp
    (measurable_id.pow_const 2)).integral_eq.trans (integral_weight_sq ν β hExp hχ)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
