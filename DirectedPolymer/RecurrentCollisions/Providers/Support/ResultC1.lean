module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (_hL2 : ∀ i : Fin d.val,
    MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  referenceWalkCollisionGreenFunction p = ∞ ↔ stepDistributionSupportAffineDimension p ≤ 2
) := by
  intro d p hL
  constructor
  · intro h
    by_contra! hd
    exact (referenceWalkCollisionGreenFunction_lt_top p hd).ne h
  · intro hd
    by_contra hf
    have hs := ENNReal.summable_toReal
      (f := fun j : ℕ+ => referenceWalkCollisionProbability p j.val) hf
    have crit := referenceWalkCollisionProbability_rpow_summable_iff_of_memLp p 0 hL
    simp only [Real.rpow_eq_pow, Real.rpow_zero, one_mul] at crit
    have hr : (stepDistributionSupportAffineDimension p : ℝ) ≤ 2 := by exact_mod_cast hd
    linarith only [hr, crit.mp hs]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
