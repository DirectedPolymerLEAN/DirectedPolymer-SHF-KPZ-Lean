module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.AverageInterval
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open OverlapAndLayerRemoval.Proofs

theorem singleton_le_sup_visit {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (N : ℕ) (x : LatticeSite d)
    (h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞)
    (k : ℕ) (hk : k ≤ N) :
    expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h k k (Nat.zero_le _) le_rfl hk ≤
      ⨆ z, polymerVisitProbability p w 0 N (Nat.zero_le _) x h ⟨k, Nat.zero_le _, hk⟩ z := by
  let r := polymerVisitProbability p w 0 N (Nat.zero_le _) x h ⟨k, Nat.zero_le _, hk⟩
  obtain ⟨hs, he, hb⟩ := polymerVisitProbability_normalization_and_bounds
    p w 0 N (Nat.zero_le _) x h ⟨k, Nat.zero_le _, hk⟩
  rw [singleton_interval_overlap_eq]
  have hbd : BddAbove (Set.range r) := ⟨1, Set.forall_mem_range.mpr fun z => (hb z).2⟩
  have hle (z) : r z ^ 2 ≤ r z * iSup r := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbd z) (hb z).1
  have hl := Summable.of_nonneg_of_le (fun z => sq_nonneg (r z)) hle (hs.mul_right (iSup r))
  exact (hl.tsum_le_tsum hle (hs.mul_right (iSup r))).trans_eq
    (by rw [tsum_mul_right, he, one_mul])

/-- Compare with any nonnegative sequence of simultaneous single-time bounds. -/
theorem full_overlap_le_average {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (x : LatticeSite d) (N : ℕ+)
    (h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞)
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hub : ∀ (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ N),
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h k k (Nat.zero_le _) le_rfl hk ≤
        u (k - 1)) :
    expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h 1 N (Nat.zero_le _) N.property le_rfl ≤
      (∑ i ∈ Finset.range (N : ℕ), u i) / (N : ℝ) := by
  unfold expectedIntervalOverlap
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let f (k : ↥(Finset.Icc 1 (N : ℕ))) := k.val - 1
  have hinj : Function.Injective f := by
    intro i j hij
    obtain ⟨hi, _⟩ := Finset.mem_Icc.mp i.property
    obtain ⟨hj, _⟩ := Finset.mem_Icc.mp j.property
    apply Subtype.ext
    unfold f at hij
    omega
  refine Finset.sum_le_sum_of_injOn f hinj.injOn ?_ ?_ (fun i _ _ => hu i)
  · intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp k.property
    exact Finset.mem_range.mpr (by unfold f; omega)
  · intro k _
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp k.property
    have ht := hub k.val h1 h2
    rw [singleton_interval_overlap_eq] at ht
    exact ht

theorem positive_index_average_zero (u : ℕ+ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ+ => (∑ i ∈ Finset.range (N : ℕ),
      u ⟨i+1, Nat.zero_lt_succ _⟩) / (N : ℝ)) atTop (𝓝 0) := by
  let f (n : ℕ) : ℕ+ := ⟨n+1, Nat.zero_lt_succ _⟩
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop a.val] with n hn
    exact hn.trans (Nat.le_succ _)
  exact (Asymptotics.isLittleO_sum_range_of_tendsto_zero
    (hu.comp hf)).tendsto_div_nhds_zero.comp tendsto_PNat_val_atTop_atTop

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
