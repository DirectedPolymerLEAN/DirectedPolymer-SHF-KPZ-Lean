module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

/-- Under a probability law an eventually almost-certain pointwise estimate
gives probabilities tending to one. Measurable supersets of the same mass
also cover events defined via almost-everywhere measurable variables. -/
lemma spine_event_probability {Ω : Type u} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (E : ℕ → Set Ω)
    (h : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∈ E n) :
    Tendsto (fun n => Q (E n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => Q (toMeasurable Q (E n))) atTop (𝓝 (Q Set.univ)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
      (fun n => measurableSet_toMeasurable Q (E n))
    filter_upwards [h] with z hz
    filter_upwards [hz] with n hn
    exact iff_of_true (subset_toMeasurable Q (E n) hn) (Set.mem_univ z)
  simpa only [measure_toMeasurable, measure_univ] using ht

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
