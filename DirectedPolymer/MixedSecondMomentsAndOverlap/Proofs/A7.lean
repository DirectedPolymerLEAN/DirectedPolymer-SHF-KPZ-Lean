module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A3
import Mathlib.Tactic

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
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

theorem sumSwap {α : Type*} (s : Finset ℕ) (u : α → ℕ → ℝ≥0∞) :
    (∑' a, ∑ k ∈ s, u a k) = ∑ k ∈ s, ∑' a, u a k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj, ENNReal.tsum_add, ih]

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
by
  intro d Ω _ p ν _ β he P _ ω hi hl m π ρ W χ b q n l h
  let F (x y : LatticeSite d) (η : Ω) := π x * ρ y * (W x n η * W y l η)
  have hm (z : LatticeSite d) (k : ℕ) : AEMeasurable (W z k) P :=
    (weightFacts p ν β he P ω hi hl m (m+k) (Nat.le_add_right _ _) z).1
  have hF (x y) : AEMeasurable (F x y) P := aemeasurable_const.mul ((hm x n).mul (hm y l))
  have hS (x) : AEMeasurable (fun η => ∑' y, F x y η) P := AEMeasurable.tsum (hF x)
  have eq (η : Ω) : (∑' x, π x * W x n η) * (∑' y, ρ y * W y l η) =
      ∑' x, ∑' y, F x y η := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro x
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => mul_mul_mul_comm _ _ _ _
  have av (x y) : (∫⁻ η, F x y η ∂P) = π x * ρ y +
      χ * ∑ k ∈ Finset.Icc 1 h, π x * ρ y *
        referenceWalkCollisionProbabilityFromSites p x y k * b (h-k) := by
    unfold F
    rw [lintegral_const_mul'' (f := fun η => W x n η * W y l η) _ ((hm x n).mul (hm y l))]
    have e : (∫⁻ η, W x n η * W y l η ∂P) = 1 + χ * ∑ k ∈ Finset.Icc 1 h,
        referenceWalkCollisionProbabilityFromSites p x y k * b (h-k) :=
      normalizedPointToPlane_mixed_second_moment p ν β he P ω hi hl m x y n l
    rw [e, mul_add, mul_one, mul_left_comm (π x * ρ y) χ, Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [eq]
  rw [lintegral_tsum hS]
  simp_rw [lintegral_tsum (hF _), av, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    sumSwap, ENNReal.tsum_mul_right, PMF.tsum_coe, mul_one]
  rfl

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
