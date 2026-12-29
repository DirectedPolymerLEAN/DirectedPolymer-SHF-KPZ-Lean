-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Endpoint overlap and weak disorder. Approved 17 December 2026, A5. -/
module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.A5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let I : ℕ → Ω → ℝ := fun n η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
    else 0
  let R : ℕ → Ω → ℝ := fun n η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 (n + 1) (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 (n + 1) (Nat.zero_le _) x h
        (n + 1) (n + 1) (Nat.zero_le _) le_rfl le_rfl
    else 0
  let F := normalizedFreeEnergy p ν β hExp hAbs
  ∀ᵐ η ∂P,
    (F < 0 ↔ 0 < Filter.liminf
      (fun N : ℕ => (∑ n ∈ Finset.range N, I n η) / (N : ℝ)) atTop) ∧
    (F < 0 ↔ 0 < Filter.liminf
      (fun N : ℕ => (∑ n ∈ Finset.range N, R n η) / (N : ℝ)) atTop)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
