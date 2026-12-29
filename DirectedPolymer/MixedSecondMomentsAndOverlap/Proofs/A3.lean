module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.CommonDuration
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

theorem normalizedPointToPlane_mixed_second_moment : (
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
  let b : ℕ → ℝ≥0∞ := fun j => ∫⁻ η, (W 0 j η) ^ 2 ∂P
  ∀ n l : ℕ, let h := min n l
    (∫⁻ η, W x n η * W y l η ∂P) =
      1 + χ * ∑ k ∈ Finset.Icc 1 h,
        referenceWalkCollisionProbabilityFromSites p x y k * b (h - k)
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl m x y W χ b n l h
  have hb (k : ℕ) : b k = CollisionSecondMoments.collisionMoment p χ k :=
    diagonalReduction p ν β he P ω hi hl m k 0
  unfold W
  rw [productReduction p ν β he P ω hi hl, mixedMoment_renewal, Finset.mul_sum]
  simp_rw [hb]
  congr 1
  apply Finset.sum_bij (fun j _ => j.val+1)
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
  · intro j _ k _ e
    exact Fin.ext (Nat.succ.inj e)
  · intro k hk
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
    exact ⟨⟨k-1, by change k ≤ min n l at h2; omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro j _
    exact mul_assoc _ _ _

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
