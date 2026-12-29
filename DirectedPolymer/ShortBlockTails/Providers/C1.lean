module

public import DirectedPolymer.ShortBlockTails.Proofs.Threshold

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Providers
public section

theorem tendsto_mul_integral_rpow_of_logarithmic_short_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (htail : HasLogarithmicShortBlockTail p ν β hExp P ω)
  (θ r : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r),
  Filter.Tendsto (fun N : ℕ => Real.rpow (N : ℝ) r *
    (∫ η, Real.rpow (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 N (Nat.zero_le N) 0).toReal θ ∂P))
    Filter.atTop (nhds 0)
) := by
  exact @DirectedPolymer.Internal.ShortBlockTails.Proofs.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail

end
end DirectedPolymer.Internal.ShortBlockTails.Providers
