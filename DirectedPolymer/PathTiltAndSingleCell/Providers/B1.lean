module

public import DirectedPolymer.PathTiltAndSingleCell.Proofs.SingleCell

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
public section

theorem normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ C : ℝ)
  (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (g : ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
      (hMeas : Measurable g) (hPos : ∀ η, 0 < g η),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      (∫⁻ η, (ENNReal.ofReal (g η)) ^ (-θ / (1 - θ)) ∂P) ≤ ENNReal.ofReal C →
      (∀ x ∈ coarseLatticeCell l 0,
        (∫⁻ η, ENNReal.ofReal (g η) *
          normalizedPointToPlanePartitionFunction p ν β hExp η
            0 n.val (Nat.zero_le _) x ∂P) ≤ ENNReal.ofReal δ) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  exact @DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell

end
end DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
