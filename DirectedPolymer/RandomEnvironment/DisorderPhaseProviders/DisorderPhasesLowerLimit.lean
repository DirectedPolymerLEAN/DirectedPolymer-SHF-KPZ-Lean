module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PhaseLimits

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem disorderPhases_iff_lowerLimit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (WeakDisorder p ν β hExp P ω x ↔
    ∀ᵐ η ∂P, 0 < normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ∧
  (StrongDisorder p ν β hExp P ω x ↔
    ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0)
) := by
  exact disorderPhases_iff_lowerLimit_proof

end
end DirectedPolymer.Internal.DisorderPhases
