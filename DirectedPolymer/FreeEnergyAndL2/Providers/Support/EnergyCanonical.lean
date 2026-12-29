module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


/-- The product disorder realizes the model at every admissible parameter. -/
lemma canonicalEnergyLaw (d : ℕ+) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let ω := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    (∀ j, IdentDistrib (ω j) id P ν) ∧ iIndepFun ω P := by
  refine ⟨fun j => ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, ?_⟩, ?_⟩
  · exact (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm
  · exact iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)

end
end DirectedPolymer.Internal.FreeEnergyAndL2
