-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Full-path overlap and the first downward crossing. Approved 21 December 2026, A4. -/
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import DirectedPolymer.OverlapAndDowncrossing.Providers.A4
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap
public import DirectedPolymer.Foundations.GibbsFactor
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let expectedCount := fun (N : ℕ+) η => (N : ℝ) * R N η
  let limit := fun η => Filter.liminf (fun N : ℕ+ => expectedCount N η) atTop
  (∀ N : ℕ+, MemLp (expectedCount N) (ENNReal.ofReal r) P) ∧
    MemLp limit (ENNReal.ofReal r) P ∧
    Tendsto (fun N : ℕ+ => eLpNorm (expectedCount N - limit) (ENNReal.ofReal r) P)
      atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.OverlapAndDowncrossing.Providers.A4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
