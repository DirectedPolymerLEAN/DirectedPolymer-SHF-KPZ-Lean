module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A7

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

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers
@[expose] public section

theorem normalizedPointToPlane_averaged_mixed_second_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (π ρ : PMF (LatticeSite d)),
  let W : LatticeSite d → ℕ → Ω → ℝ≥0∞ := fun z k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) z
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j => ∫⁻ η, (W 0 j η) ^ 2 ∂P
  let q : ℕ → ℝ≥0∞ := fun k =>
    ∑' x, ∑' y, π x * ρ y * referenceWalkCollisionProbabilityFromSites p x y k
  ∀ n l : ℕ, let h := min n l
    (∫⁻ η, (∑' x, π x * W x n η) * (∑' y, ρ y * W y l η) ∂P) =
      1 + χ * ∑ k ∈ Finset.Icc 1 h, q k * b (h - k)
) :=
  @DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs.normalizedPointToPlane_averaged_mixed_second_moment

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Providers
