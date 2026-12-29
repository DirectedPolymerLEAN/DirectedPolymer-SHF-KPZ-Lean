module

public import DirectedPolymer.CollisionSecondMoments.Environment
public import DirectedPolymer.CollisionSecondMoments.WalkBound
public import DirectedPolymer.CollisionSecondMoments.UniformIntegrability
public import DirectedPolymer.DisorderPhases

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

theorem second_moment_bound_and_weak_disorder : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hSmall : normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p < 1) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x
  (∀ n : ℕ, (∫⁻ η, (W n η) ^ 2 ∂P) ≤
    (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹) ∧
  UniformIntegrable (fun n : ℕ => fun η : Ω => (W n η).toReal) 1 P ∧
  WeakDisorder p ν β hExp P ω x
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw hSmall x
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le n) x
  let C : ℝ≥0∞ := (1-normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p)⁻¹
  have hbound (n : ℕ) : (∫⁻ η, W n η ^ 2 ∂P) ≤ C := by
    change (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le n) x ^ 2 ∂P) ≤ _
    rw [partition_second_moment_eq_collision_moment p ν β hExp P ω hMeas hIndep hLaw]
    exact uniform_collision_moment_bound p (normalizedDisorderWeightVariance ν β hExp) hSmall n
  have hC : C ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hSmall))
  have hW (n : ℕ) : Measurable (W n) :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P ω hMeas hIndep hLaw 0 n (Nat.zero_le n) x).1
  have hui := uniformIntegrable_toReal_of_uniform_square_bound P W hW C hC hbound
  exact ⟨hbound, hui, (disorderPhases_iff_uniformIntegrable p ν β hExp P ω hMeas hIndep hLaw x).1.mpr hui⟩

end
end DirectedPolymer.Internal.CollisionSecondMoments
