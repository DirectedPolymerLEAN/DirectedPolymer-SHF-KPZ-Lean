-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
import DirectedPolymer.PredictiveOverlapAndSecondMoments.Providers.A5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

theorem normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν →
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let I : ℕ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
    else 0
  let A : ℝ := (∑ k ∈ Finset.range (N : ℕ), ∫ η, I k η ∂P) / (N : ℝ)
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ k, Integrable (I k) P) ∧ c * A ≤ -F ∧ -F ≤ C * A
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
