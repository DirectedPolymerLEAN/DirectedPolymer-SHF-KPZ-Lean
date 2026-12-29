module

public import DirectedPolymer.Renewal.RenewalMassFunction
import DirectedPolymer.BasicRenewalEstimates.ConvolutionTotals
import DirectedPolymer.BasicRenewalEstimates.MassFunctionBound
import DirectedPolymer.Frozen.RenewalEquations.LastGap
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Topology
open scoped BigOperators
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

open DirectedPolymer.Internal.BasicRenewal

theorem tail_partition (a : ℕ → ℝ) (ha : Summable a) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) + (∑' k : ℕ, a (n+k)) = ∑' i, a i := by
  simpa only [Nat.add_comm n] using ha.sum_add_tsum_nat_add n

private theorem cumulative (a U : ℕ → ℝ) (h0 : U 0 = 1)
    (hu : ∀ n, U (n+1) = ∑ i ∈ Finset.range (n+1), a i * U (n-i)) :
    let A := fun n => ∑ k ∈ Finset.range (n+1), U k
    ∀ n, A n = 1 + ∑ i ∈ Finset.range n, a i * A (n-(i+1)) := by
  intro A n
  have step (k : ℕ) : A (k+1) = A k + U (k+1) := Finset.sum_range_succ U _
  have init : A 0 = 1 := by simp [A, h0]
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [step, ih, hu, Finset.sum_range_succ (fun i => a i * U (n-i)),
      Finset.sum_range_succ (fun i => a i * A (n+1-(i+1))), Nat.sub_self, Nat.sub_self, init,
      h0, add_assoc, ← add_assoc (∑ i ∈ Finset.range n, _), ← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n+1-(i+1) = (n-(i+1))+1 by omega, step, mul_add,
      show n-(i+1)+1 = n-i by omega]

/-- We use the last gap so that every mass starts at the original time. -/
theorem renewal_partial_sums (q : ℕ+ → ℝ) (m : ℕ) :
    let a := fun i : ℕ => q ⟨i+1, Nat.succ_pos _⟩
    let U := fun k => renewalMassFunction (fun _ j => q j) m (m+k) (Nat.le_add_right m k)
    let A := fun n => ∑ k ∈ Finset.range (n+1), U k
    ∀ n, A n = 1 + ∑ i ∈ Finset.range n, a i * A (n-(i+1)) := by
  intro a U
  apply cumulative a U (mass_self _ m _)
  intro n
  dsimp only [U]
  rw [renewalMassFunction_eq_sum_last_gap _ _ _ _ (by omega)]
  let f (j : ℕ) := U j * a (n-j)
  calc
    _ = ∑ j : Fin (m + (n+1) - m), f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      have := j.isLt
      dsimp only [f, a, U]
      congr 2
      apply Subtype.ext
      dsimp
      omega
    _ = ∑ j ∈ Finset.range (n+1), f j := by
      rw [Fin.sum_univ_eq_sum_range f, Nat.add_sub_cancel_left]
    _ = _ := by
      rw [← Finset.sum_range_reflect f]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      dsimp only [f]
      rw [show n+1-1-i=n-i by omega, show n-(n-i)=i by omega, mul_comm]

theorem renewal_tails (q : ℕ+ → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : Summable q)
    (hr : (∑' j, q j) < 1) (m : ℕ) :
    let H := (1 - ∑' j, q j)⁻¹
    let a := fun i : ℕ => q ⟨i+1, Nat.succ_pos _⟩
    let Q := fun n : ℕ => ∑' k : ℕ, a (n+k)
    let U := fun k => renewalMassFunction (fun _ j => q j) m (m+k) (Nat.le_add_right m k)
    let A := fun n => ∑ k ∈ Finset.range (n+1), U k
    let T := fun n => ∑' k : ℕ, U (n+k+1)
    (∀ n, A n + T n = H) ∧ (∀ n, 0 ≤ T n) ∧ Antitone T ∧
      Tendsto T atTop (𝓝 0) ∧
      ∀ n, T n = H * Q n + ∑ i ∈ Finset.range n, a i * T (n-(i+1)) := by
  intro H a Q U A T
  obtain ⟨hU, ht⟩ := renewal_mass_summable_and_tsum q hq hs hr m
  have hU0 (k : ℕ) : 0 ≤ U k :=
    (mass_nonneg_and_le_one (fun _ => q) (fun _ => hq) (fun _ => hs)
      (fun _ => hr.le) m (m+k) _).1
  have ht' : (∑' k, U k) = H := by simpa only [one_div] using ht
  have part (n) : A n + T n = H := by
    simpa only [A, T, Nat.add_right_comm n 1] using (tail_partition U hU (n+1)).trans ht'
  refine ⟨part, fun n => tsum_nonneg (fun i => hU0 _), ?_, ?_, ?_⟩
  · intro i j hij
    have hm : A i ≤ A j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hij)) (fun k _ _ => hU0 k)
    linarith only [hm, part i, part j]
  · have hv := (tendsto_sum_nat_add U).comp (tendsto_add_atTop_nat 1)
    apply hv.congr'
    filter_upwards with n
    exact tsum_congr (fun k => congrArg U (show k + (n+1) = n+k+1 by omega))
  · intro n
    have ha : Summable a := (Equiv.pnatEquivNat.symm.summable_iff).mpr hs
    have hqsum : (∑ i ∈ Finset.range n, a i) + Q n = ∑' j, q j :=
      (tail_partition a ha n).trans (Equiv.pnatEquivNat.symm.tsum_eq q)
    have hgeom : (1 - ∑' j, q j) * H = 1 := mul_inv_cancel₀ (sub_pos.mpr hr).ne'
    have comb : (∑ i ∈ Finset.range n, a i * A (n-(i+1))) +
        (∑ i ∈ Finset.range n, a i * T (n-(i+1))) = (∑ i ∈ Finset.range n, a i) * H := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, part]
    have recA : A n = 1 + ∑ i ∈ Finset.range n, a i * A (n-(i+1)) :=
      renewal_partial_sums q m n
    linarith only [comb, hgeom, congrArg (· * H) hqsum, part n, recA]

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
