-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Endpoint overlap and weak disorder. Approved 17 December 2026, B1. -/
module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  let a := ∫ r, max 0 (Y r - 1) ∂ν
  0 < a ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (k : ℕ+) (N : ℕ) (hkN : (k : ℕ) ≤ N)
  (L : ℝ) (hL : 0 < L),
  let W : ℕ → Ω → ℝ := fun n η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le n) x).toReal
  let M : Ω → ℝ := fun η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ y : LatticeSite d, polymerVisitProbability p w 0 N (Nat.zero_le _) x h
        ⟨(k : ℕ), Nat.zero_le _, hkN⟩ y
    else 0
  Integrable (fun η => W N η * M η) P ∧
    (∫ η, W N η * M η ∂P) ≤
      (L / a) * (∫ η, |W N η - W ((k : ℕ) - 1) η| ∂P) +
        ∫ r in {r | L < Y r}, Y r ∂ν
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
