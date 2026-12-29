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

theorem C6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  let P : Measure (ℕ → LatticeSite d) := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let L := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
    ⨆ n : ℕ, (pathCollisionLocalTime n (fun i => z.1 i.val) (fun i => z.2 i.val) : ℝ≥0∞)
  Measurable L ∧
  (∀ k : ℕ, P.prod P {z | (k : ℝ≥0∞) ≤ L z} = referenceWalkMeetingProbability p ^ k ∧
    P.prod P {z | L z = (k : ℝ≥0∞)} =
      referenceWalkMeetingProbability p ^ k * (1 - referenceWalkMeetingProbability p)) ∧
  P.prod P {z | L z = ∞} = if referenceWalkMeetingProbability p = 1 then 1 else 0
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.C6

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
