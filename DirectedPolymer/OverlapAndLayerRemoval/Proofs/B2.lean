module
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.FiniteVolume.Identities.ZeroDuration
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

theorem point_congr_on_arrivals {d : ℕ+} (p : PMF (LatticeSite d))
    (w u : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (m n : ℕ) (h : m ≤ n)
    (x y : LatticeSite d)
    (hw : ∀ j : ℕ+ × LatticeSite d, m < j.1.val → j.1.val ≤ n → w j = u j) :
    pointToPointPartitionFunction p w m n h x y =
      pointToPointPartitionFunction p u m n h x y := by
  rw [pointToPointPartitionFunction_eq_increment_sum, pointToPointPartitionFunction_eq_increment_sum]
  apply tsum_congr
  intro a
  have he : incrementSiteWeight w m x a = incrementSiteWeight u m x a := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hw _ (by dsimp; omega) (by dsimp; omega)]
  simp only [incrementPolymerWeight, he]

theorem removed_step {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (k : ℕ) (z y : LatticeSite d) :
    pointToPointPartitionFunction p (weightWithoutTimeLayer w ⟨k+1, Nat.succ_pos k⟩)
      k (k+1) (Nat.le_succ k) z y = p (y-z) := by
  rw [pointToPointPartitionFunction_eq_increment_sum, Nat.add_sub_cancel_left]
  let e : PathIncrements d 1 ≃ LatticeSite d := Equiv.funUnique (Fin 1) (LatticeSite d)
  have aux (a : PathIncrements d 1) : z + ∑ i : Fin 1, a i = y ↔ e a = y-z := by
    rw [eq_sub_iff_add_eq, add_comm (e a)]
    simp [e]
  simp_rw [aux]
  have hf (a : PathIncrements d 1) :
      incrementPolymerWeight p (weightWithoutTimeLayer w ⟨k+1, Nat.succ_pos k⟩) k z a = p (e a) := by
    simp [incrementPolymerWeight, referencePathProbability, incrementSiteWeight,
      weightWithoutTimeLayer, e]
    split_ifs with h
    · simp
    · exact (h (Subtype.ext rfl)).elim
  simp_rw [hf]
  exact (e.tsum_eq (fun b => if b = y-z then p b else 0)).trans (tsum_ite_eq _ _)

theorem removed_prefix {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (m k : ℕ) (h : m ≤ k)
    (x y : LatticeSite d) :
    pointToPointPartitionFunction p (weightWithoutTimeLayer w ⟨k+1, Nat.succ_pos k⟩)
      m k h x y = pointToPointPartitionFunction p w m k h x y := by
  apply point_congr_on_arrivals
  intro j _ hj
  have hn : j.1 ≠ (⟨k+1, Nat.succ_pos k⟩ : ℕ+) := by
    intro he
    have he' : j.1.val = k+1 := congrArg (fun t : ℕ+ => t.val) he
    omega
  simp [weightWithoutTimeLayer,hn]

theorem removed_terminal {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (m k : ℕ) (h : m ≤ k)
    (x : LatticeSite d) :
    pointToPlanePartitionFunction p (weightWithoutTimeLayer w ⟨k+1, Nat.succ_pos k⟩)
      m (k+1) (h.trans (Nat.le_succ k)) x =
    pointToPlanePartitionFunction p w m k h x := by
  rw [concatenate_pointToPlane p _ m k (k+1) h (Nat.le_succ k)]
  unfold pointToPlanePartitionFunction
  apply tsum_congr
  intro z
  simp_rw [removed_prefix, removed_step]
  have hp : (∑' y, p (y - z)) = 1 :=
    ((Equiv.subRight z).tsum_eq (fun b => p b)).trans p.tsum_coe
  rw [hp, mul_one]

theorem polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
  (hPrev : pointToPlanePartitionFunction p w m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x ≠ ∞),
  let w' := weightWithoutTimeLayer w ⟨n, Nat.zero_lt_of_lt hmn⟩
  pointToPlanePartitionFunction p w' m n hmn.le x =
    pointToPlanePartitionFunction p w m (n - 1) (Nat.le_sub_one_of_lt hmn) x ∧
  ∃ hf : pointToPlanePartitionFunction p w' m n hmn.le x ≠ ∞,
    ∀ y, polymerVisitProbability p w' m n hmn.le x hf ⟨n, hmn.le, le_rfl⟩ y =
      predictiveEndpointProbability p w m n hmn x hPrev y
) :=
by
  intro d p w m n hmn x hPrev
  obtain _ | k := n
  · exact (Nat.not_lt_zero _ hmn).elim
  intro u
  let hm : m ≤ k := Nat.le_of_lt_succ hmn
  have he := removed_terminal p w m k hm x
  have hf : pointToPlanePartitionFunction p u m (k+1) hmn.le x ≠ ∞ := he ▸ hPrev
  refine ⟨he, hf, ?_⟩
  intro y
  let Z := pointToPlanePartitionFunction p w m k hm x
  let a := pointToPointPartitionFunction p w m k hm x
  have hZ : Z ≠ 0 := (pointToPlanePartitionFunction_pos _ _ _ _ _ _).ne'
  have ha (z) : a z ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top
    (show ∑' i, a i ≠ ∞ from hPrev) z
  rw [polymerVisitProbability_eq_partition_function_ratio p u m (k+1) hmn.le x hf
    (k+1) hmn.le le_rfl y, zero_duration_pointToPlane, mul_one]
  change (pointToPointPartitionFunction p (weightWithoutTimeLayer w ⟨k+1, Nat.succ_pos k⟩)
    m (k+1) _ x y / pointToPlanePartitionFunction p
      (weightWithoutTimeLayer w ⟨k+1,Nat.succ_pos k⟩) m (k+1) _ x).toReal = _
  rw [he, concatenate_pointToPoint p _ m k (k+1) hm (Nat.le_succ k)]
  simp_rw [removed_prefix, removed_step]
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ENNReal.tsum_toReal_eq]
  · unfold predictiveEndpointProbability
    apply tsum_congr
    intro z
    rw [polymerVisitProbability_eq_partition_function_ratio p w m (k+1-1) hm x hPrev (k+1-1) hm le_rfl z, zero_duration_pointToPlane,
      mul_one, div_eq_mul_inv, mul_right_comm, ENNReal.toReal_mul]
    rfl
  · intro z
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ha z) (p.apply_ne_top _))
      (ENNReal.inv_ne_top.mpr hZ)

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
