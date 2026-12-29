module

public import DirectedPolymer.Renewal.RenewalMassFunction
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.PartialSums
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Filter Topology
open scoped BigOperators
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

private theorem integral_bounds (p : ℝ) (hp : p < -1) (n : ℕ) (hn : 0 < n) :
    let P := ∑' k : ℕ, ((↑(n+k+1) : ℝ) ^ p)
    let c := (-(p+1))⁻¹
    c * ((n : ℝ)+1) ^ (p+1) ≤ P ∧ P ≤ c * (n : ℝ) ^ (p+1) := by
  intro P c
  have mono (x : ℝ) (hx : 0 < x) : AntitoneOn (fun y : ℝ => y ^ p) (Set.Ici x) :=
    fun _ hy _ _ hyz => Real.rpow_le_rpow_of_nonpos (hx.trans_le hy) hyz (by linarith)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm : (0 : ℝ) < (↑(n+1) : ℝ) := by positivity
  have lo := AntitoneOn.integral_le_tsum_comp_add (n+1) (mono _ hm)
    (Real.summable_nat_rpow.mpr hp) (fun _ hy => Real.rpow_nonneg (hm.trans hy).le _)
  have hi := AntitoneOn.tsum_comp_add_le_integral n (mono _ hn')
    (integrableOn_Ioi_rpow_of_lt hp hn') (fun _ hy => Real.rpow_nonneg (hn'.trans hy).le _)
  rw [integral_Ioi_rpow_of_lt hp hm] at lo
  rw [integral_Ioi_rpow_of_lt hp hn'] at hi
  constructor
  · have eq : c * ((n : ℝ)+1) ^ (p+1) = -(↑(n+1) : ℝ) ^ (p+1) / (p+1) := by
      rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      unfold c
      rw [inv_neg]
      ring
    rw [eq]
    exact lo.trans_eq (tsum_congr fun k => by rw [show k+(n+1) = n+k+1 by omega])
  · apply le_trans (b := ∑' k : ℕ, ((↑(k+n+1) : ℝ) ^ p))
    · exact le_of_eq (tsum_congr fun k => by rw [Nat.add_comm n k])
    refine hi.trans_eq ?_
    unfold c
    rw [inv_neg, div_eq_mul_inv]
    ring

/-- From local upper and lower bounds, derive both tail hypotheses without
a pointwise asymptotic. The argument is on the real, zero-indexed sequence. -/
theorem power_tails (a : ℕ → ℝ) (hs : Summable a) (p : ℝ) (hp : p < -1)
    (l u : ℝ) (hl : 0 < l) (hu : 0 < u)
    (ha : ∀ i : ℕ, l * (↑(i+1) : ℝ) ^ p ≤ a i ∧ a i ≤ u * (↑(i+1) : ℝ) ^ p) :
    let Q := fun n : ℕ => ∑' k : ℕ, a (n+k)
    (∀ n, 0 < Q n) ∧
    Tendsto (fun n => Q (n+1) / Q n) atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Q (n/2) ≤ C * Q n) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (p+1) ≤ Q n ∧ Q n ≤ C * (n : ℝ) ^ (p+1) := by
  intro Q
  have pos (i : ℕ) : 0 < a i :=
    lt_of_lt_of_le (by positivity) (ha i).1
  have sumA (n : ℕ) : Summable (fun k : ℕ => a (n+k)) :=
    ((summable_nat_add_iff n).mpr hs).congr (fun k => by rw [Nat.add_comm])
  have hQ (n) : 0 < Q n :=
    (pos (n+0)).trans_le ((sumA n).le_tsum 0 fun _ _ => (pos _).le)
  let c := (-(p+1))⁻¹
  have hneg : p+1 < 0 := by linarith
  have hc : 0 < c := inv_pos.mpr (neg_pos.mpr hneg)
  let L := l*c
  let U := u*c
  have hL : 0 < L := mul_pos hl hc
  have hU : 0 < U := mul_pos hu hc
  have bounds (n : ℕ) (hn : 0 < n) :
      L * ((n : ℝ)+1) ^ (p+1) ≤ Q n ∧ Q n ≤ U * (n : ℝ) ^ (p+1) := by
    let f := fun k : ℕ => (↑(n+k+1) : ℝ) ^ p
    have hf : Summable f := ((summable_nat_add_iff (n+1)).mpr
      (Real.summable_nat_rpow.mpr hp)).congr fun k => by
        dsimp only [f]
        rw [show k+(n+1) = n+k+1 by omega]
    obtain ⟨lo, hi⟩ := integral_bounds p hp n hn
    unfold L U
    rw [mul_assoc, mul_assoc u]
    constructor
    · refine (mul_le_mul_of_nonneg_left lo hl.le).trans ?_
      rw [← tsum_mul_left]
      exact (hf.mul_left l).tsum_le_tsum (fun k => (ha (n+k)).1) (sumA n)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hi hu.le)
      rw [← tsum_mul_left]
      exact (sumA n).tsum_le_tsum (fun k => (ha (n+k)).2) (hf.mul_left u)
  refine ⟨hQ, ?_, ?_, ?_⟩
  · have vane : Tendsto (fun n : ℕ => u / L * (1 / ((n : ℝ)+1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u/L)
    have hvan : Tendsto (fun n => a n / Q n) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vane
        (Eventually.of_forall fun n => div_nonneg (pos n).le (hQ n).le) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hx : 0 < (n : ℝ)+1 := by positivity
      have hx' := Real.rpow_pos_of_pos hx p
      have hi := (ha n).2
      rw [Nat.cast_add, Nat.cast_one] at hi
      refine (div_le_div₀ (mul_nonneg hu.le hx'.le) hi
        (mul_pos hL (Real.rpow_pos_of_pos hx (p+1))) (bounds n hn).1).trans_eq ?_
      rw [Real.rpow_add hx, Real.rpow_one]
      field_simp
    have hlim := hvan.const_sub 1
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards with n
    have hn := tail_partition a hs n
    have hm := tail_partition a hs (n+1)
    rw [Finset.sum_range_succ] at hm
    have eq : Q (n+1) = Q n - a n := by
      unfold Q
      linarith only [hn, hm]
    rw [eq, sub_div, div_self (hQ n).ne']
  · refine ⟨U * (3 : ℝ) ^ (-(p+1)) / L, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hh : 0 < n/2 := by omega
    refine (bounds _ hh).2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bounds n (by omega)).1 (by positivity))
    have hpow' := Real.rpow_le_rpow_of_nonpos (z := p+1)
      (show (0:ℝ) < ((n:ℝ)+1)/3 by positivity)
      (show ((n : ℝ)+1)/3 ≤ ↑(n/2) from by
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)]
        exact_mod_cast (show n+1 ≤ n/2*3 by omega)) hneg.le
    rw [Real.div_rpow (by positivity) (by positivity)] at hpow'
    refine (mul_le_mul_of_nonneg_left hpow' hU.le).trans_eq ?_
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  · refine ⟨L * (2 : ℝ) ^ (p+1), U, by positivity, hU, fun n hn => ⟨?_, (bounds n hn).2⟩⟩
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)]
    refine le_trans ?_ (bounds n hn).1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (show n+1 ≤ 2*n by omega)) hneg.le) hL.le

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
