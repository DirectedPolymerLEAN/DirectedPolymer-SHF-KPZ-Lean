module

public import DirectedPolymer.PathTiltAndSingleCell.Proofs.SingleCell

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
public section

theorem normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c),
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (A : Set ((ℕ+ × LatticeSite d) → ℝ)) (hA : MeasurableSet A),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      P A ≤ ENNReal.ofReal ε →
      (∀ x ∈ coarseLatticeCell l 0,
        sizeBiasedDisorderMeasure p ν β hExp P (fun j η => η j)
          0 n.val (Nat.zero_le _) x Aᶜ ≤ ENNReal.ofReal ε) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ -(2 * Real.log 2) / (n.val : ℝ) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  exact @DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event

end
end DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
