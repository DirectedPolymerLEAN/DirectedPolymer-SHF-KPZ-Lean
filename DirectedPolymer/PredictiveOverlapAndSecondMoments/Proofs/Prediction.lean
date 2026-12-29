module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums

import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

set_option maxHeartbeats 600000 in
theorem predictiveEndpointProbability_normalization_and_overlap_bounds : (
∀ {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m (n - 1)
      (Nat.le_sub_one_of_lt hmn) x ≠ ∞),
  let π := predictiveEndpointProbability p w m n hmn x hFinite
  HasSum π 1 ∧ (∀ y, 0 ≤ π y ∧ π y ≤ 1) ∧
  Summable (fun y => π y ^ 2) ∧
  0 < predictiveEndpointOverlap p w m n hmn x hFinite ∧
  predictiveEndpointOverlap p w m n hmn x hFinite ≤ 1
) := by
  intro d p w m n hmn x hf
  let μ := polymerVisitProbability p w m (n - 1) (Nat.le_sub_one_of_lt hmn) x hf
    ⟨n - 1, Nat.le_sub_one_of_lt hmn, le_rfl⟩
  obtain ⟨hs, he, hb⟩ := polymerVisitProbability_normalization_and_bounds p w m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x hf ⟨n - 1, Nat.le_sub_one_of_lt hmn, le_rfl⟩
  let π := predictiveEndpointProbability p w m n hmn x hf
  let f (z y : LatticeSite d) := μ z * (p (y - z)).toReal
  have nn (z y) : 0 ≤ f z y := mul_nonneg (hb z).1 ENNReal.toReal_nonneg
  have row (z) : HasSum (f z) (μ z) := by
    have hp : HasSum (fun y => (p (y - z)).toReal) 1 :=
      ((Equiv.subRight z).hasSum_iff (f := fun y => (p y).toReal)).mpr
        ((GibbsOverlap.pmf_real_summable p).hasSum_iff.mpr (GibbsOverlap.pmf_real_sum p))
    simpa only [mul_one] using hp.mul_left (μ z)
  have prod : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry f) (fun z => nn z.1 z.2)).2
      ⟨fun z => (row z).summable, ?_⟩
    exact (show Summable μ from hs).congr (fun z => (row z).tsum_eq.symm)
  have hsum : HasSum π 1 := by
    have flip := ((Equiv.prodComm _ _).summable_iff (f := Function.uncurry f)).mpr prod
    have hπ : Summable π :=
      ((summable_prod_of_nonneg (f := fun z : LatticeSite d × LatticeSite d => f z.2 z.1) (fun z => nn z.2 z.1)).mp flip).2
    apply hπ.hasSum_iff.mpr
    change ∑' y, ∑' z, f z y = 1
    rw [prod.tsum_comm]
    exact (tsum_congr fun z => (row z).tsum_eq).trans he
  have hp (y) : 0 ≤ π y := tsum_nonneg (fun z => nn z y)
  have h1 (y) : π y ≤ 1 := (hsum.summable.le_tsum y (fun i _ => hp i)).trans_eq hsum.tsum_eq
  have hsq (y) : π y ^ 2 ≤ π y := by
    rw [sq]
    exact mul_le_of_le_one_right (hp y) (h1 y)
  have ss := Summable.of_nonneg_of_le (fun y => sq_nonneg (π y)) hsq hsum.summable
  have hex : ∃ y, 0 < π y := by
    by_contra! h
    have hz : π = 0 := funext fun y => le_antisymm (h y) (hp y)
    have hh := hsum.tsum_eq
    simp [hz] at hh
  obtain ⟨y, hy⟩ := hex
  exact ⟨hsum, fun i => ⟨hp i, h1 i⟩, ss,
    ss.tsum_pos (fun i => sq_nonneg _) y (pow_pos hy 2),
    (ss.tsum_le_tsum hsq hsum.summable).trans_eq hsum.tsum_eq⟩

theorem singleStepPlane {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (k : ℕ) (z : LatticeSite d) :
    pointToPlanePartitionFunction p w k (k+1) (Nat.le_succ k) z =
      ∑' y, p (y-z) * ENNReal.ofReal (w (⟨k+1, Nat.succ_pos k⟩, y)).val := by
  rw [pointToPlanePartitionFunction_eq_increment_sum, Nat.add_sub_cancel_left]
  let e : PathIncrements d 1 ≃ LatticeSite d :=
    (Equiv.funUnique (Fin 1) (LatticeSite d)).trans (Equiv.addLeft z)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  have he : e a = z + a default := rfl
  rw [he, add_sub_cancel_left]
  simp [incrementPolymerWeight, referencePathProbability, incrementSiteWeight,
    incrementPrefixSum]

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
