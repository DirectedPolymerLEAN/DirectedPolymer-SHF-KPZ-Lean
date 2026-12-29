module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section



/-- At positive inverse temperature the normalized weight cannot be almost surely
one unless the disorder itself is constant. -/
lemma weight_nonconstant (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hne : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (β : ℝ) (hb : 0 < β)
    (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    ¬ (∀ᵐ r ∂ν, (normalizedDisorderWeight ν β e r).val = 1) := by
  intro h
  apply hne
  refine ⟨cgf id ν β / β, ?_⟩
  filter_upwards [h] with r hr
  change Real.exp (β * r - cgf id ν β) = 1 at hr
  rw [eq_div_iff hb.ne', mul_comm]
  exact sub_eq_zero.mp ((Real.exp_eq_one_iff _).mp hr)

end
end DirectedPolymer.Internal.CriticalInverseTemperature
