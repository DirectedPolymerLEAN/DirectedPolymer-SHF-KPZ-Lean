module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.CollisionTwoSided

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Providers
public section

theorem referenceWalkCollisionProbability_two_sided_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let s := stepDistributionSupportAffineDimension p
  let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+,
    let a := Real.rpow (n : ℝ) (-(s : ℝ) / 2)
    let q := referenceWalkCollisionProbability p (n : ℕ)
    ENNReal.ofReal ((9 / (16 * (4 * Real.sqrt M + 1) ^ s)) * a) ≤ q ∧
      q ≤ ENNReal.ofReal (C * a)
) := by
  exact DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs.referenceWalkCollisionProbability_two_sided_of_memLp

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Providers
