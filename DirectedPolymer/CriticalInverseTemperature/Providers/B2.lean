module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature.Providers
@[expose] public section


theorem weakDisorder_zero : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (x : LatticeSite d),
  WeakDisorder p ν 0 (by simp) P ω x
) := by
  intro d Ω _ p ν _ P _ ω x
  have he : Integrable (fun r : ℝ => Real.exp (0 * r)) ν := by simp
  refine Eventually.of_forall fun ζ => ⟨1, one_pos, ?_⟩
  have h (n : ℕ) : normalizedPointToPlanePartitionFunction p ν 0 he
      (fun j => ω j ζ) 0 n (Nat.zero_le n) x = 1 := by
    rw [(normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights
      p ν 0 he (fun j => ω j ζ) 0 n (Nat.zero_le n) x 0).2,
      pointToPlanePartitionFunction_eq_tsum]
    simp only [unnormalizedPolymerWeight, normalized_pathWeight_eq_prod,
      normalizedDisorderWeight, zero_mul, cgf_zero, sub_zero, Real.exp_zero,
      ENNReal.ofReal_one, Finset.prod_const_one, mul_one]
    exact referencePathProbability_total p _
  simp only [h, ENNReal.ofReal_one]
  exact tendsto_const_nhds

end
end DirectedPolymer.Internal.CriticalInverseTemperature.Providers
