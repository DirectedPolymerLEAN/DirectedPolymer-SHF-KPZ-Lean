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

theorem A3 : (
∀ {Ω : Type u} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
  (X : Ω → ℝ) (hX : Integrable X P),
  ConvexOrder (P.map (P[X | m])) (P.map X)
) := by
  intro Ω m mΩ P hP hm X hX
  have hZ : Integrable (P[X | m]) P := integrable_condExp
  refine ⟨inferInstance,
    inferInstance,
    (integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable).mpr hZ,
    (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).mpr hX, ?_⟩
  intro f hf hfi hfj
  have hi := (integrable_map_measure hfi.aestronglyMeasurable hZ.aemeasurable).mp hfi
  have hj := (integrable_map_measure hfj.aestronglyMeasurable hX.aemeasurable).mp hfj
  have hle := hf.map_condExp_le_of_finiteDimensional hm hX hj
  rw [integral_map hZ.aemeasurable hfi.aestronglyMeasurable,
      integral_map hX.aemeasurable hfj.aestronglyMeasurable]
  exact (integral_mono_ae hi integrable_condExp hle).trans_eq (integral_condExp hm)

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
