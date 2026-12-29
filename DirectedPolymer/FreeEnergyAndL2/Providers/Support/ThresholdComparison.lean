module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdOrder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section



lemma threshold_le_critical : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
  l2CriticalInverseTemperature p ν ≤ criticalInverseTemperature p ν
) := by
  intro d p ν _
  by_contra! bad
  obtain ⟨b, hb, hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp bad
  obtain ⟨e, hs⟩ := below_threshold p ν b b.property (by simpa using hb')
  let Ω := (ℕ+ × LatticeSite d) → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let ω := fun (j : ℕ+ × LatticeSite d) (ζ : Ω) => ζ j
  have hi : iIndepFun ω P :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hl : ∀ j, IdentDistrib (ω j) id P ν := fun j =>
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans
        Measure.map_id.symm⟩
  have hw := (normalizedPointToPlane_second_moment_bound_and_weakDisorder
    p ν b e P ω measurable_pi_apply hi hl hs 0).2.2
  exact hb.not_ge (le_sSup ⟨b,e,rfl,hw⟩)

end
end DirectedPolymer.Internal.FreeEnergyAndL2
