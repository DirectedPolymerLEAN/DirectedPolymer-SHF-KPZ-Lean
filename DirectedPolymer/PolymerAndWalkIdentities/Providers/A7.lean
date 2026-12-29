module

public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Site

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
public section

theorem A7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ω) m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m < a) (hab : a ≤ b) (hbN : b ≤ N),
  let time := fun k : ↥(Finset.Icc a b) =>
    (⟨k.val, lt_of_le_of_lt (Nat.zero_le m)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+)
  (∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d,
    (deriv (fun r : ℝ => Real.log
      (pointToPlanePartitionFunction p
        (gibbsFactor β (Function.update ω (time k, y) r)) m N hmN x).toReal)
      (ω (time k, y))) ^ 2) =
    β ^ 2 * ((Finset.Icc a b).card : ℝ) *
      expectedIntervalOverlap p (gibbsFactor β ω) m N hmN x hf a b hma.le hab hbN
) := @DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs.A7

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Providers
