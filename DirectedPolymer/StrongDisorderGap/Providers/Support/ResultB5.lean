module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenComparison
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultB4
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem B5 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)
) := by
  exact comparison_at_fixed_walk B4

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
