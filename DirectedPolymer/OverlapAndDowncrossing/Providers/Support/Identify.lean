module
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.PairPast
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs
variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r => Real.exp (β*r)) ν)
    (v : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d)

theorem pair_normalize (f : ℕ → ℝ≥0∞) (n : ℕ)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β v) 0 n (Nat.zero_le _) x ≠ ∞) :
    pairSum p (normalizedGibbsFactor ν β e v) x f n =
      (normalizedPointToPlanePartitionFunction p ν β e v 0 n (Nat.zero_le _) x)^2 *
      polymerPairExpectation p (gibbsFactor β v) 0 n n (Nat.zero_le _) (Nat.zero_le _)
        x x hf hf (fun s t => f (pathCollisionLocalTime n s t)) := by
  let W := normalizedPointToPlanePartitionFunction p ν β e v 0 n (Nat.zero_le _) x
  let q := polymerMeasure p (gibbsFactor β v) 0 n (Nat.zero_le _) x hf
  have hw (s : PathIncrements d n) :
      incrementPolymerWeight p (normalizedGibbsFactor ν β e v) 0 x s = W * q s :=
    (unnormalizedPolymerWeight_eq_incrementPolymerWeight p _ 0 n (Nat.zero_le _) x s).symm.trans
      (weightTimesProbability p ν β e v 0 n (Nat.zero_le _) x hf s).symm
  unfold pairSum polymerPairExpectation
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  apply tsum_congr
  intro t
  rw [hw,hw,sq,mul_mul_mul_comm W (q s),mul_assoc (W * W)]

theorem pair_count (N : ℕ+)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β v) 0 N (Nat.zero_le _) x ≠ ∞) :
    (pairSum p (normalizedGibbsFactor ν β e v) x (fun k => k) N).toReal =
      (normalizedPointToPlanePartitionFunction p ν β e v 0 N (Nat.zero_le _) x).toReal^2 *
        ((N : ℝ) * expectedIntervalOverlap p (gibbsFactor β v) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl) := by
  rw [pair_normalize p ν β e v x _ N hf, ENNReal.toReal_mul, ENNReal.toReal_pow]
  congr 1
  let w := gibbsFactor β v
  let R := expectedIntervalOverlap p w 0 N (Nat.zero_le _) x hf 1 N
    (Nat.zero_le _) N.property le_rfl
  let q := polymerMeasure p w 0 N (Nat.zero_le _) x hf
  let F (u : PathIncrements d N × PathIncrements d N) := (pathCollisionLocalTime N u.1 u.2 : ℝ)
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.property
  -- Adapt the finite-time indexing in MixedSecondMomentsAndOverlap.Proofs.overlapFromPaths.
  have e : R = ∑' s, ∑' t, (q s).toReal * (q t).toReal * (F (s,t) / (N : ℝ)) := by
    unfold R
    refine (expectedIntervalOverlap_eq_two_independent_polymer_paths p w 0 N (Nat.zero_le _) x hf 1 N (Nat.zero_le _) N.property le_rfl).trans ?_
    apply tsum_congr
    intro s
    apply tsum_congr
    intro t
    congr 1
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    congr 1
    unfold F pathCollisionLocalTime
    push_cast
    let e : Fin N ≃ ↥(Finset.Icc 1 (N:ℕ)) :=
      ⟨fun i => ⟨i.val+1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩⟩,
        fun i => ⟨i.val-1, by have h := Finset.mem_Icc.mp i.property; omega⟩,
        fun i => Fin.ext (by simp), fun i => Subtype.ext (by
          have h := Finset.mem_Icc.mp i.property; change i.val-1+1=i.val; omega)⟩
    symm
    apply Fintype.sum_equiv e
    intro j
    simp only [e, Equiv.coe_fn_mk, pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add,
      add_right_inj]
  let L (s t : PathIncrements d N) := (pathCollisionLocalTime N s t : ℝ≥0∞)
  have hle (s : PathIncrements d (N.val - 0)) : (∑' t, q s * q t * L s t) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun t =>
      mul_le_mul_right (show L s t ≤ (N.val : ℝ≥0∞) from by
        unfold L
        exact_mod_cast countLe N s t) _) ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (q.apply_ne_top s) (by simp))
  change (∑' s, ∑' t, q s * q t * L s t).toReal = (N : ℝ) * R
  rw [e, ENNReal.tsum_toReal_eq hle, ← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [ENNReal.tsum_toReal_eq (fun t => ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (q.apply_ne_top s) (q.apply_ne_top t)) (by simp [L])), ← tsum_mul_left]
  apply tsum_congr
  intro t
  simp only [ENNReal.toReal_mul, L, ENNReal.toReal_natCast, F]
  field_simp

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
