module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.FiniteCoordinates
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/- The one-site update argument in FreeEnergyLimits.measurePreserving_coordinate_update
is used with nonidentical laws. Its resampling calculation builds on the library's
adaptation of Google DeepMind's directed-polymer concentration code, Apache-2.0,
91adefe6461210c45db016e24d90cbff62062886. -/
lemma change_site_law {J : Type*} [Fintype J] [DecidableEq J]
    (ρ : J → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : J) :
    MeasurePreserving (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1)
      (ν.prod (Measure.pi ρ)) (Measure.pi (Function.update ρ j ν)) := by
  have (i : J) : IsProbabilityMeasure (Function.update ρ j ν i) := by
    by_cases hi : i = j
    · rw [hi, Function.update_self]; infer_instance
    · rw [Function.update_of_ne hi]; infer_instance
  classical
  have hm : Measurable (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hij : i = j
    · subst hij; simpa only [Function.update_self] using measurable_fst
    · simp only [Function.update_of_ne hij]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1) ⁻¹' (Set.univ.pi s) =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) := by
    ext ⟨a, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h j, ?_⟩
      intro i
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Set.mem_univ]
      · simpa only [Function.update_of_ne hij] using h i
    · rintro ⟨ha, hx⟩ i
      by_cases hij : i = j
      · subst hij; simpa only [Function.update_self] using ha
      · simpa only [Function.update_of_ne hij] using hx i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i : J, ρ i (Function.update s j Set.univ i) =
      ∏ i ∈ Finset.univ.erase j, ρ i (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => Function.update ρ j ν i (s i))
    (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
