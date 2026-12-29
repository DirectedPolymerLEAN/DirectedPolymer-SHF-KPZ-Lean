-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.HigherMoments.Providers.WeakDisorderCriterion

public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem weakDisorder_of_uniform_rpow_moment_bound : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (q : ℝ) (_hq : 1 < q)
  (C : ℝ≥0∞) (_hC : C ≠ ∞),
  (∀ N : ℕ, (∫⁻ z,
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j z) 0 N (Nat.zero_le N) x) ^ q ∂P) ≤ C) →
    WeakDisorder p ν β hExp P ω x
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.HigherMoments.weakDisorder_of_uniform_rpow_moment_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
