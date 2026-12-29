module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA4
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers
@[expose] public section


theorem neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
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
  let W : ℕ → Ω → ℝ := fun n η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le n) x).toReal
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  ∀ᵐ η ∂P, Wlim η = 0 →
    ∀ᶠ N : ℕ in atTop,
      c * (∑ n ∈ Finset.range N, I n η) ≤ -Real.log (W N η) ∧
      -Real.log (W N η) ≤ C * (∑ n ∈ Finset.range N, I n η)
) := by
  exact DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder.Providers
