module
public import DirectedPolymer.Frozen.WeightedCollisionSummability.Criterion
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.SimpleSymmetricSupportDimension
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/-- At power zero the summability criterion requires dimension strictly
larger than two. The borderline dimension two is included here. -/
lemma green_low {d : ℕ+} (h : (d : ℕ) < 3) :
    referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) = ⊤ := by
  by_contra hfinite
  have hs := ENNReal.summable_toReal
    (f := fun j : ℕ+ => referenceWalkCollisionProbability (simpleSymmetricStepDistribution d) j.val)
    hfinite
  have crit := referenceWalkCollisionProbability_rpow_summable_iff_of_memLp
    (simpleSymmetricStepDistribution d) 0
    (simpleSymmetricStepDistribution_mean_and_second_moment d).2.1
  simp only [stepDistributionSupportAffineDimension_simpleSymmetric, Real.rpow_eq_pow,
    Real.rpow_zero, one_mul] at crit
  have hd : (d.val : ℝ) ≤ 2 := by exact_mod_cast (show d.val ≤ 2 by omega)
  linarith only [hd, crit.mp hs]

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
