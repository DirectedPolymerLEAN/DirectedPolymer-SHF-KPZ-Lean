module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.FiniteComparison
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenApprox
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem B4 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n₀ : ℕ+) (g : ℝ≥0)
  (_hMargin : 1 < normalizedDisorderWeightVariance ν β hExp * (g : ℝ≥0∞)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ+) (p : PMF (LatticeSite d))
      (_hGreen : (g : ℝ≥0∞) ≤ truncatedCollisionGreenFunction p n₀.val 0 0)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)
) := by
  intro ν _ β hExp n₀ g hMargin
  exact comparison_of_finite ν β hExp n₀ g hMargin (finite_comparison ν β hExp n₀)

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
