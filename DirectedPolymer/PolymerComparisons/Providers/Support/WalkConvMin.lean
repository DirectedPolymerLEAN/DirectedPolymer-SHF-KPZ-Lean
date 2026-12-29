module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/-- Applying the cap before averaging gives a lower bound for the cap of the
average. Measure preservation identifies each integrated summand. -/
lemma walk_convolution_min {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (W : Ω → ℝ≥0∞) (hm : Measurable W)
    (r : ι → ℝ≥0∞) (hr : ∑' i, r i = 1)
    (T : ι → Ω → Ω) (hT : ∀ i, MeasurePreserving (T i) P P) (c : ℝ≥0∞) :
    (∫⁻ η, min (W η) c ∂P) ≤ ∫⁻ η, min (∑' i, r i * W (T i η)) c ∂P := by
  let F := fun η => min (W η) c
  have hF : Measurable F := hm.min measurable_const
  have hmeas (i : ι) : Measurable (fun η => F (T i η)) := hF.comp (hT i).measurable
  calc
    _ = ∑' i, r i * ∫⁻ η, F η ∂P := by rw [ENNReal.tsum_mul_right, hr, one_mul]
    _ = ∑' i, ∫⁻ η, r i * F (T i η) ∂P := by
      apply tsum_congr
      intro i
      rw [lintegral_const_mul _ (hmeas i), (hT i).lintegral_comp hF]
    _ = ∫⁻ η, ∑' i, r i * F (T i η) ∂P :=
      (lintegral_tsum (fun i => (measurable_const.mul (hmeas i)).aemeasurable)).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro η
      apply le_min
      · exact ENNReal.tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le
      · calc
          _ ≤ ∑' i, r i * c := ENNReal.tsum_le_tsum fun i =>
            mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le
          _ = c := by rw [ENNReal.tsum_mul_right, hr, one_mul]

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
