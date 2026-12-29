module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Corollaries

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments
public section

theorem simpleSymmetric_weakDisorder_of_variance_mul_green_le_one : (
∀ {d : ℕ+} (_hd3 : 3 ≤ (d : ℕ))
  {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
    WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x
) := by
  exact Critical.critical_weak_disorder

end
end DirectedPolymer.Internal.HigherMoments
