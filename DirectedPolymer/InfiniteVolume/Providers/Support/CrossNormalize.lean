module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossStep
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.Identify
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs

/-- Reindexing at one time groups two independent paths by the common site. -/
lemma equal_visit_sum {α γ : Type*} [DecidableEq γ] (q : PMF α) (g : α → γ) :
    (∑' s, ∑' t, q s * q t * (if g s = g t then (1 : ℝ≥0∞) else 0)) =
      ∑' y : γ, ENNReal.ofReal (((q.map g) y).toReal ^ 2) := by
  have he (s : α) : (∑' t, q s * q t * (if g s = g t then (1 : ℝ≥0∞) else 0)) =
      q s * (q.map g) (g s) := by
    simp only [PMF.map_apply, ← ENNReal.tsum_mul_left, mul_ite, mul_zero, mul_one]
  simp_rw [he]
  refine (tsum_group_endpoint (fun s => q s) g (fun y => (q.map g) y)).trans ?_
  refine tsum_congr fun y => ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((q.map g).apply_ne_top y), sq]
  congr 1
  rw [PMF.map_apply]
  refine tsum_congr fun t => ?_
  by_cases h : g t = y
  · simp [h]
  · simp [h, Ne.symm h]

lemma sum_lateMeetings {d : ℕ+} (m n : ℕ) (x : LatticeSite d) (q : PMF (PathIncrements d n))
    (v : ℕ → LatticeSite d → ℝ)
    (hv : ∀ (k : ℕ) (hk : k < n) (y : LatticeSite d),
      v k y = ((q.map (fun s => pathPosition 0 n x s ⟨k+1, Nat.zero_le _, hk⟩)) y).toReal) :
    (∑' s, ∑' t, q s * q t * lateMeetings m n s t) =
      ∑ k ∈ Finset.Ico m n, ∑' y, ENNReal.ofReal ((v k y)^2) := by
  let F (k : ℕ) (s t : PathIncrements d n) : ℝ≥0∞ :=
    q s * q t * (if incrementPrefixSum s (k+1) = incrementPrefixSum t (k+1) then 1 else 0)
  have hs (s) : (∑' t, q s * q t * lateMeetings m n s t) =
      ∑ k ∈ Finset.Ico m n, ∑' t, F k s t := by
    simp_rw [lateMeetings, Finset.mul_sum]
    exact Summable.tsum_finsetSum (f := fun k t => F k s t) (fun _ _ => ENNReal.summable)
  simp_rw [hs]
  rw [Summable.tsum_finsetSum (f := fun k s => ∑' t, F k s t) (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := (Finset.mem_Ico.mp hk).2
  simp_rw [hv k hkn]
  rw [← equal_visit_sum]
  simp only [F, pathPosition_eq_incrementPrefixSum, Nat.sub_zero, add_right_inj]

/-- The weight calculation follows pair_normalize in OverlapAndDowncrossing.
The cutoff remains on the meeting times throughout. -/
lemma identify_weightedLateMeetings {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : ℝ) (e : Integrable (fun r => Real.exp (β*r)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (m n : ℕ)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) 0 n (Nat.zero_le _) x ≠ ∞)
    (v : ℕ → LatticeSite d → ℝ)
    (hv : ∀ (k : ℕ) (hk : k < n) (y : LatticeSite d),
      v k y = polymerVisitProbability p (gibbsFactor β ξ) 0 n (Nat.zero_le _) x hf
        ⟨k+1, Nat.zero_le _, hk⟩ y) :
    weightedLateMeetings p (normalizedGibbsFactor ν β e ξ) x m n =
      (normalizedPointToPlanePartitionFunction p ν β e ξ 0 n (Nat.zero_le _) x)^2 *
      ∑ k ∈ Finset.Ico m n, ∑' y, ENNReal.ofReal ((v k y)^2) := by
  let W := normalizedPointToPlanePartitionFunction p ν β e ξ 0 n (Nat.zero_le _) x
  let q := polymerMeasure p (gibbsFactor β ξ) 0 n (Nat.zero_le _) x hf
  have hw (s : PathIncrements d n) :
      incrementPolymerWeight p (normalizedGibbsFactor ν β e ξ) 0 x s = W * q s :=
    (unnormalizedPolymerWeight_eq_incrementPolymerWeight p _ 0 n (Nat.zero_le _) x s).symm.trans
      (weightTimesProbability p ν β e ξ 0 n (Nat.zero_le _) x hf s).symm
  rw [← sum_lateMeetings m n x q v hv]
  unfold weightedLateMeetings
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => tsum_congr fun t => ?_
  rw [hw,hw,sq,mul_mul_mul_comm W (q s),mul_assoc (W * W)]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
