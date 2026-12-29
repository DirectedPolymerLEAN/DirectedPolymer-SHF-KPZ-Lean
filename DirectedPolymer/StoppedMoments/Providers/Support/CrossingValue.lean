module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma crossing_sum {Ω : Type u} (W : ℕ → Ω → ℝ≥0∞) (A : ℝ≥0∞) (ζ : Ω) :
    valueAtFirstCrossing W A ζ =
      ∑' n : ℕ, {z | firstCrossingTime W A z = (n : WithTop ℕ)}.indicator (W n) ζ := by
  by_cases h : firstCrossingTime W A ζ = ⊤
  · simp [(B1 W A ζ).2.2.1 h, Set.indicator, h]
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp h
  rw [tsum_eq_single j]
  · rw [(B1 W A ζ).2.2.2 j hj.symm, Set.indicator_of_mem (show ζ ∈
        {z | firstCrossingTime W A z = (j : WithTop ℕ)} from hj.symm)]
  · intro k hk
    apply Set.indicator_of_notMem
    simp [hj.symm, Ne.symm hk]

lemma crossing_aemeasurable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → ℝ≥0∞) (hw : ∀ n, AEMeasurable (W n) P) (A : ℝ≥0∞) :
    AEMeasurable (valueAtFirstCrossing W A) P := by
  let Y := fun n => (hw n).mk (W n)
  have hm : ∀ n, Measurable (Y n) := fun n => (hw n).measurable_mk
  have hhit (n : ℕ) : MeasurableSet {z | firstCrossingTime Y A z = (n : WithTop ℕ)} := by
    have had : Adapted (Filtration.const ℕ ‹MeasurableSpace Ω› le_rfl) Y := hm
    exact (had.isStoppingTime_hittingAfter (n := 1) (measurableSet_Ici (a := A))).measurableSet_eq n
  have h : Measurable (valueAtFirstCrossing Y A) := by
    rw [show valueAtFirstCrossing Y A = _ from funext (crossing_sum Y A)]
    exact Measurable.tsum (fun n => (hm n).indicator (hhit n))
  apply h.aemeasurable.congr
  filter_upwards [ae_all_iff.mpr (fun n => (hw n).ae_eq_mk)] with z hz
  have he : firstCrossingTime W A z = firstCrossingTime Y A z := by
    simp only [firstCrossingTime, hittingAfter, Y, hz]
  rw [crossing_sum Y A, crossing_sum W A]
  apply tsum_congr
  intro n
  simp only [Set.indicator, Set.mem_ofPred_eq, he, hz, Y]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
