module

public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionConcatenation
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairWeight
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.SpatialLogVariance
public section

open Internal Internal.CollisionSecondMoments Internal.OverlapAndLayerRemoval.Proofs
open Internal.MixedSecondMomentsAndOverlap.Proofs

-- Any positive site weight. Turning the first m layers into ones
-- gives exactly the free transition average for the suffix.
theorem free_prefix {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (m n : ℕ) (hmn : m ≤ n)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) :
    let u := fun j : ℕ+ × LatticeSite d => if m < j.1.val then w j else ⟨1, one_pos⟩
    pointToPlanePartitionFunction p u 0 n (Nat.zero_le n) x =
    ∑' y, referenceWalkTransitionProbability p 0 m (Nat.zero_le m) x y *
      pointToPlanePartitionFunction p w m n hmn y := by
  intro u
  rw [pointToPlanePartitionFunction_concatenation p u 0 m n (Nat.zero_le m) hmn]
  apply tsum_congr
  intro y
  have first : pointToPointPartitionFunction p u 0 m (Nat.zero_le m) x y =
      referenceWalkTransitionProbability p 0 m (Nat.zero_le m) x y := by
    rw [point_congr_on_arrivals p u (fun _ => ⟨1, one_pos⟩) 0 m (Nat.zero_le m) x y
      (fun j _ hj => ite_eq_right (not_lt.mpr hj))]
    simp [pointToPointPartitionFunction, referenceWalkTransitionProbability,
      unnormalizedPolymerWeight, pathWeight]
  rw [first]
  congr 1
  unfold pointToPlanePartitionFunction
  apply tsum_congr
  intro z
  exact point_congr_on_arrivals p u w m n hmn y z (fun j hj _ => ite_eq_left hj)

-- The same product on a fixed full path equals the product over a filtered arrival set.
theorem suffix_product {d : ℕ+} (x : LatticeSite d) (m n : ℕ)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (a : PathIncrements d (n - 0)) :
    let u := fun j : ℕ+ × LatticeSite d => if m < j.1.val then w j else ⟨1, one_pos⟩
    let S := Finset.univ.image (pathArrival 0 n (Nat.zero_le n) x a)
    ENNReal.ofReal (pathWeight u 0 n (Nat.zero_le n) x a).val =
      ∏ q ∈ S.filter (fun j => m < j.1.val), ENNReal.ofReal (w q).val := by
  intro u S
  rw [Finset.prod_filter, show S = _ from rfl,
    Finset.prod_image (pathArrival_injective 0 n (Nat.zero_le n) x a).injOn]
  change ENNReal.ofReal (∏ j, (u (pathArrival 0 n (Nat.zero_le n) x a j)).val) = _
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (u _).property.le)]
  apply Finset.prod_congr rfl
  intro j _
  simp only [u]
  split <;> simp_all

theorem transition_mass {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d) (s : ℕ) :
    HasSum (referenceWalkTransitionProbability p 0 s (Nat.zero_le s) x) 1 := by
  apply ENNReal.summable.hasSum_iff.mpr
  unfold referenceWalkTransitionProbability
  rw [ENNReal.tsum_comm]
  simpa using referencePathProbability_total p (s - 0)

theorem smooth_zero {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ) :
    (∑' y, referenceWalkTransitionProbability p 0 0 (Nat.zero_le _) x y *
      normalizedPointToPlanePartitionFunction p ν β hExp ω 0 n (Nat.zero_le _) y) =
      normalizedPointToPlanePartitionFunction p ν β hExp ω 0 n (Nat.zero_le _) x := by
  simp_rw [normalized_pointToPlane_eq]
  have h := free_prefix p x 0 n (Nat.zero_le n) (normalizedGibbsFactor ν β hExp ω)
  simpa only [ite_eq_left (PNat.pos _)] using h.symm

theorem smoothed_path_sum {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (s n : ℕ) (hs : s ≤ n) :
    let S := fun a : PathIncrements d (n - 0) =>
      (Finset.univ.image (pathArrival 0 n (Nat.zero_le n) x a)).filter (fun j => s < j.1.val)
    (∑' y, referenceWalkTransitionProbability p 0 s (Nat.zero_le s) x y *
      normalizedPointToPlanePartitionFunction p ν β hExp ω s n hs y) =
    ∑' a, referencePathProbability p a *
      ∏ q ∈ S a, ENNReal.ofReal (normalizedDisorderWeight ν β hExp (ω q)).val := by
  intro S
  simp_rw [normalized_pointToPlane_eq]
  rw [← free_prefix p x s n hs (normalizedGibbsFactor ν β hExp ω),
    pointToPlanePartitionFunction_eq_tsum]
  apply tsum_congr
  intro a
  exact congrArg (referencePathProbability p a * ·)
    (suffix_product x s n (normalizedGibbsFactor ν β hExp ω) a)

end
end DirectedPolymer.Internal.SpatialLogVariance
