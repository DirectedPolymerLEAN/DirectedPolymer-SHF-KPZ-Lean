module

public import DirectedPolymer.ShortBlockTails.Proofs.Threshold

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Providers
public section

theorem exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (htail : HasLogarithmicShortBlockTail (simpleSymmetricStepDistribution d)
    ν β hExp P ω),
  ∃ N : ℕ+, (∫ η, Real.sqrt (normalizedPointToPlanePartitionFunction
    (simpleSymmetricStepDistribution d) ν β hExp (fun j => ω j η)
    0 N.val (Nat.zero_le _) 0).toReal ∂P) ≤
      1 / (Real.sqrt 2 * (2 * (N : ℝ) + 1) ^ (d : ℕ))
) := by
  exact @DirectedPolymer.Internal.ShortBlockTails.Proofs.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail

end
end DirectedPolymer.Internal.ShortBlockTails.Providers
