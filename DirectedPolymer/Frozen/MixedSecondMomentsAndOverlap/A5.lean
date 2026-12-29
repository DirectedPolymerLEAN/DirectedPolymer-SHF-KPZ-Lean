-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4
import DirectedPolymer.MixedSecondMomentsAndOverlap.Providers.A5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

theorem normalizedPointToPlane_covariance_limit_and_error : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x y : LatticeSite d),
  let W : LatticeSite d → ℕ → Ω → ℝ≥0∞ := fun z k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) z
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let b : ℕ → ℝ≥0∞ := fun j => ∫⁻ η, (W 0 j η) ^ 2 ∂P
  let C : ℕ → ℕ → ℝ := fun n l =>
    cov[fun η => (W x n η).toReal, fun η => (W y l η).toReal; P]
  let Wlim : LatticeSite d → Ω → ℝ := fun z η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) z).toReal
  let B := (1 - χ * G)⁻¹
  let L := (χ * referenceWalkCollisionGreenFunctionFromSites p x y * B).toReal
  χ * G < 1 →
    cov[Wlim x, Wlim y; P] = L ∧
    (⨆ n : ℕ, ⨆ l : ℕ, C n l) = L ∧
    Tendsto (fun n => C n n) atTop (𝓝 L) ∧
    (∀ n l, 0 ≤ C n l ∧ C n l ≤ L ∧ L - C n l ≤ B.toReal - (b (min n l)).toReal)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers.normalizedPointToPlane_covariance_limit_and_error
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
