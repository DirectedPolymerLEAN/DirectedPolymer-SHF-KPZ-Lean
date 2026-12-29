module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.Count
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

/-!
Adapted from the full-path overlap formalization,
`Internal/RenewalComparison/CountRecurrence.lean`. See docs/SOURCES.md.
The namespace and independent library imports replace the paper context.
The first-gap recurrence sums over the positive gaps within the time horizon. -/

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer.Internal.RenewalCounts.Basic
public section

theorem summable_and_tsum_positive_gap_window (N : ℕ) (f : ℕ+ → ℝ) :
    Summable (fun x : ℕ+ => if (x : ℕ) ≤ N then f x else 0) ∧
      (∑' x : ℕ+, if (x : ℕ) ≤ N then f x else 0) =
        ∑ r : ↥(Finset.Icc (1 : ℕ) N),
          f ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩ := by
  let g : ↥(Finset.Icc (1 : ℕ) N) → ℕ+ := fun r =>
    ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩
  let s := Finset.univ.image g
  have hmem (x : ℕ+) : x ∈ s ↔ (x : ℕ) ≤ N := by
    constructor
    · intro hx
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hx
      subst x
      exact (Finset.mem_Icc.mp r.property).2
    · intro hx
      let r : ↥(Finset.Icc (1 : ℕ) N) :=
        ⟨x.val, Finset.mem_Icc.mpr ⟨x.pos, hx⟩⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Subtype.ext rfl⟩
  have hzero (x : ℕ+) (hx : x ∉ s) : (if (x : ℕ) ≤ N then f x else 0) = 0 :=
    ite_eq_right (fun h => hx ((hmem x).mpr h))
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  change (∑ x ∈ Finset.univ.image g, if (x : ℕ) ≤ N then f x else 0) = _
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    exact ite_eq_left (Finset.mem_Icc.mp r.property).2
  · intro r _ r' _ heq
    exact Subtype.ext (congrArg PNat.val heq)

theorem renewal_count_transform_first_gap (K : PMF ℕ+) (a : ℝ)
    (N : ℕ) (hN : 0 < N) :
    renewalCountLaplaceTransform K a N =
      (∑' x : ℕ+, if N < (x : ℕ) then (K x).toReal else 0) +
        Real.exp (-a) *
          (∑ r : ↥(Finset.Icc (1 : ℕ) N),
            (K ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
              (Finset.mem_Icc.mp r.property).1⟩).toReal *
              renewalCountLaplaceTransform K a (N - r.val)) := by
  have hK : Summable (fun x : ℕ+ => (K x).toReal) :=
    ENNReal.summable_toReal K.tsum_coe_ne_top
  have htail : Summable (fun x : ℕ+ => if N < (x : ℕ) then (K x).toReal else 0) :=
    (hK.indicator {x : ℕ+ | N < (x : ℕ)}).congr
      (fun x => by simp only [Set.indicator_apply, Set.mem_ofPred_eq])
  obtain ⟨hwin, hwin_sum⟩ := summable_and_tsum_positive_gap_window N
    (fun x => (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)))
  rw [renewal_count_transform_first_gap_series K a N hN]
  calc
    _ = ∑' x : ℕ+, ((if N < (x : ℕ) then (K x).toReal else 0) +
          Real.exp (-a) *
            (if (x : ℕ) ≤ N then
              (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)) else 0)) := by
      apply tsum_congr
      intro x
      by_cases hx : (x : ℕ) ≤ N
      · simp only [hx, ite_true, not_lt.mpr hx, ite_false, zero_add]
        ring
      · simp only [hx, ite_false, lt_of_not_ge hx, ite_true, mul_one, mul_zero, add_zero]
    _ = (∑' x : ℕ+, if N < (x : ℕ) then (K x).toReal else 0) +
        ∑' x : ℕ+, Real.exp (-a) *
          (if (x : ℕ) ≤ N then
            (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)) else 0) :=
      htail.tsum_add (hwin.mul_left (Real.exp (-a)))
    _ = (∑' x : ℕ+, if N < (x : ℕ) then (K x).toReal else 0) +
        Real.exp (-a) *
          (∑' x : ℕ+, if (x : ℕ) ≤ N then
            (K x).toReal * renewalCountLaplaceTransform K a (N - (x : ℕ)) else 0) := by
      rw [hwin.tsum_mul_left]
    _ = _ := by
      rw [hwin_sum]
      rfl

theorem pmf_real_hasSum (K : PMF ℕ+) : HasSum (fun r : ℕ+ => (K r).toReal) 1 := by
  have hs := ENNReal.summable_toReal K.tsum_coe_ne_top
  have hm : (∑' r : ℕ+, (K r).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun r => K.apply_ne_top r), K.tsum_coe]
    rfl
  exact hm ▸ hs.hasSum

theorem positive_window_sum_eq_fin (N : ℕ) (f : ℕ+ → ℝ) :
    (∑ r : ↥(Finset.Icc (1 : ℕ) N),
      f ⟨r.val, Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp r.property).1⟩) =
      ∑ j : Fin N, f ⟨j.val + 1, Nat.succ_pos j.val⟩ :=
  ((timeIndexEquiv N).sum_comp _).symm

theorem renewal_count_transform_first_gap_fin (K : PMF ℕ+) (a : ℝ) (N : ℕ) :
    renewalCountLaplaceTransform K a N =
      (∑' r : ℕ+, if N < (r : ℕ) then (K r).toReal else 0) +
        Real.exp (-a) *
          ∑ j : Fin N,
            (K ⟨j.val + 1, Nat.succ_pos j.val⟩).toReal *
              renewalCountLaplaceTransform K a (N - (j.val + 1)) := by
  by_cases hN : N = 0
  · subst N
    rw [renewal_count_transform_zero]
    simp only [Fin.sum_univ_zero, mul_zero, add_zero]
    have hsum := (pmf_real_hasSum K).tsum_eq
    simpa only [PNat.pos, ite_true] using hsum.symm
  · rw [renewal_count_transform_first_gap K a N (Nat.pos_of_ne_zero hN)]
    have hw := positive_window_sum_eq_fin N (fun r =>
      (K r).toReal * renewalCountLaplaceTransform K a (N - (r : ℕ)))
    exact congrArg (fun s : ℝ =>
      (∑' r : ℕ+, if N < (r : ℕ) then (K r).toReal else 0) + Real.exp (-a) * s) hw

theorem renewal_count_transform_first_gap_range (K : PMF ℕ+) (a : ℝ) (N : ℕ) :
    renewalCountLaplaceTransform K a N =
      (∑' r : ℕ+, if N < (r : ℕ) then (K r).toReal else 0) +
        Real.exp (-a) *
          ∑ j ∈ Finset.range N,
            (K (Nat.succPNat j)).toReal *
              renewalCountLaplaceTransform K a (N - (j + 1)) := by
  rw [renewal_count_transform_first_gap_fin]
  have hs := Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    (K (Nat.succPNat j)).toReal * renewalCountLaplaceTransform K a (N - (j + 1))) N
  exact congrArg (fun s : ℝ =>
    (∑' r : ℕ+, if N < (r : ℕ) then (K r).toReal else 0) + Real.exp (-a) * s) hs

end
end DirectedPolymer.Internal.RenewalCounts.Basic
