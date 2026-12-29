module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section



/-- Map the entire field to the product space, then translate the starting site. -/
lemma canonical_phases : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (ζ : ℕ+ × LatticeSite d → ℝ) => ζ j
  (WeakDisorder p ν β hExp P ω x ↔ WeakDisorder p ν β hExp Q X 0) ∧
  (StrongDisorder p ν β hExp P ω x ↔ StrongDisorder p ν β hExp Q X 0)
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl x Q X
  obtain ⟨f, hm, hf, hν, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hiX : iIndepFun X Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ => id) (fun _ => measurable_id)
  have hmX : ∀ j, Measurable (X j) := fun j => measurable_pi_apply j
  have hlX : ∀ j, IdentDistrib (X j) id Q ν := fun j =>
    ⟨(hmX j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hfield : IdentDistrib (fun ζ j => f j ζ) id P Q := by
    refine ⟨(Measurable.of_eval (fun j => hm j)).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [hf.map_fun_eq_infinitePi_map hm, Measure.map_id]
    have hmap : (fun j => (P.map (f j))) = (fun _ : ℕ+ × LatticeSite d => ν) :=
      funext fun j => (hν j).map_eq.trans Measure.map_id
    rw [hmap]
  have hd := (DisorderPhases.lowerLimit_identDistrib_sites p ν β e P f hm hf hν x 0).trans
    (hfield.comp (DisorderPhases.lowerLimit_measurable_field p ν β e 0))
  obtain ⟨hw, hs⟩ := phases_congr p ν β e P ω f he x
  obtain ⟨wf, sf⟩ := disorderPhases_iff_lowerLimit p ν β e P f hm hf hν x
  obtain ⟨wx, sx⟩ := disorderPhases_iff_lowerLimit p ν β e Q X hmX hiX hlX 0
  rw [hw, hs, wf, sf, wx, sx]
  have hpos : MeasurableSet {v : ℝ≥0∞ | 0 < v} := measurableSet_lt measurable_const measurable_id
  have hz : MeasurableSet {v : ℝ≥0∞ | v = 0} := measurableSet_eq_fun measurable_id measurable_const
  exact ⟨⟨hd.ae_snd hpos, hd.symm.ae_snd hpos⟩, ⟨hd.ae_snd hz, hd.symm.ae_snd hz⟩⟩

end
end DirectedPolymer.Internal.CriticalInverseTemperature
