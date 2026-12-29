module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


/-- Extend a continuous zero function from the half-open interval. -/
lemma energyEndpointZero (β : ℝ) (hp : 0 < β) (f : Set.Icc 0 β → ℝ)
    (hc : Continuous f) (hz : ∀ t : Set.Icc 0 β, (t : ℝ) < β → f t = 0) :
    f ⟨β, hp.le, le_rfl⟩ = 0 := by
  let b : Set.Icc 0 β := ⟨β, hp.le, le_rfl⟩
  have h : Set.EqOn f (fun _ => 0) (Set.Iio b) := fun t ht => hz t ht
  have hne : (Set.Iio b).Nonempty := ⟨⟨0, le_rfl, hp.le⟩, hp⟩
  have hclosed := h.closure hc continuous_const
  rw [closure_Iio' hne] at hclosed
  exact hclosed (show b ∈ Set.Iic b from le_rfl)

end
end DirectedPolymer.Internal.FreeEnergyAndL2
