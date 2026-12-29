module

public import DirectedPolymer.PathTiltAndSingleCell.Proofs.PathAverage

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
public section

theorem lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P)
  (G : Set (PathIncrements d (n - m))) (M δ : ℝ≥0∞)
  (hM : ∀ᵐ η ∂P, g η ≤ M)
  (hGood : ∀ a ∈ G,
    (∫⁻ η, g η ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a)) ≤ δ),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  (∫⁻ η, g η * normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) ≤ δ * μ G + M * μ Gᶜ
) := by
  exact @DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths

end
end DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
