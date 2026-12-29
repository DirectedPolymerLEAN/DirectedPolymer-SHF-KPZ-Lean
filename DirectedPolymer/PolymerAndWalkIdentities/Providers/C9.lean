module

public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Collision

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
public section

theorem C9 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hTransient : referenceWalkMeetingProbability p < 1)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let V := normalizedDisorderWeightVariance ν β hExp
  ((⨆ n : ℕ, M n) < ∞ ↔ V * referenceWalkCollisionGreenFunction p < 1) ∧
  (V * referenceWalkCollisionGreenFunction p < 1 ↔
    Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) *
      (referenceWalkMeetingProbability p).toReal < 1)
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C9

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
