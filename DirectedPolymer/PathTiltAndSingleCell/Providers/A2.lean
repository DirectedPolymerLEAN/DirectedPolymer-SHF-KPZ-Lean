module

public import DirectedPolymer.PathTiltAndSingleCell.Proofs.PathAverage

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
public section

theorem lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (a : PathIncrements d (n - m)) (B : Finset (ℕ+ × LatticeSite d))
  (g : (↥B → ℝ) → ℝ≥0∞) (hg : Measurable g),
  let X := fun η (j : ↥B) => ω j.val η
  let Pblock := P.withDensity (fun η => ENNReal.ofReal
    (finiteEnvironmentTiltDensity (fun _ : ↥B => ν)
      (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m n hmn x a))
      (fun _ => β) (fun _ _ => hExp) (X η)))
  (∫⁻ η, g (X η) ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a)) =
    ∫⁻ η, g (X η) ∂Pblock
) := by
  exact @DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt

end
end DirectedPolymer.Internal.PathTiltAndSingleCell.Providers
