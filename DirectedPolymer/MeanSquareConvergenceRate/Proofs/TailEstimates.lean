module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Filter Topology
open scoped BigOperators
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

theorem tail_interval {a Q : ℕ → ℝ}
    (hp : ∀ n, (∑ i ∈ Finset.range n, a i) + Q n = ∑' i, a i)
    {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, a i = Q m - Q n := by
  rw [Finset.sum_Ico_eq_sub _ hmn]
  linarith only [hp m, hp n]

theorem ratio_shift {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n)
    (hs : Tendsto (fun n => Q (n+1) / Q n) atTop (𝓝 1)) (b : ℕ) :
    Tendsto (fun n => Q (n-b) / Q n) atTop (𝓝 1) := by
  induction b with
  | zero =>
    simp only [Nat.sub_zero, fun n => div_self (hQ n).ne']
    exact tendsto_const_nhds
  | succ b ih =>
    have hh := (hs.inv₀ one_ne_zero).comp (tendsto_sub_atTop_nat (b+1))
    have step := hh.mul ih
    rw [inv_one, one_mul] at step
    apply step.congr'
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    dsimp only [Function.comp_apply]
    rw [inv_div, show n-(b+1)+1 = n-b by omega, div_mul_div_cancel₀ (hQ (n-b)).ne']

/-- The coefficients on gaps at most half the duration have asymptotic total
equal to the mass of the original gap distribution. -/
theorem small_gaps {a Q : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hQ : ∀ n, 0 < Q n) (hm : Antitone Q)
    (hr : Tendsto (fun n => Q (n+1) / Q n) atTop (𝓝 1))
    (C : ℝ) (hc : 0 < C) (hh : ∀ᶠ n in atTop, Q (n/2) ≤ C * Q n) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n/2), a i * (Q (n-(i+1)) / Q n))
      atTop (𝓝 (∑' i, a i)) := by
  let f := fun n i : ℕ => if i < n/2 then a i * (Q (n-(i+1)) / Q n) else 0
  have point (i : ℕ) : Tendsto (fun n => f n i) atTop (𝓝 (a i)) := by
    have z := (ratio_shift hQ hr (i+1)).const_mul (a i)
    rw [mul_one] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop (2*(i+1))] with n hn
    exact (ite_eq_left (show i < n/2 by omega)).symm
  have dom : ∀ᶠ n in atTop, ∀ i, ‖f n i‖ ≤ a i * C := by
    filter_upwards [hh] with n hn i
    dsimp only [f]
    split
    · rename_i hi
      have hd := div_nonneg (hQ (n-(i+1))).le (hQ n).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha i) hd)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hQ n)).mpr
        ((hm (show n/2 ≤ n-(i+1) by omega)).trans hn)) (ha i)
    · rw [norm_zero]
      exact mul_nonneg (ha i) hc.le
  apply (tendsto_tsum_of_dominated_convergence (hs.mul_right C) point dom).congr'
  filter_upwards with n
  rw [tsum_eq_sum (s := Finset.range (n/2)) (fun i hi => ite_eq_right (mt Finset.mem_range.mpr hi))]
  exact Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))

/-- Large gaps ending within a fixed distance of the cutoff have negligible
mass. For the other large gaps the remaining tail is uniformly small. -/
theorem large_gaps {a Q T : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ n, (∑ i ∈ Finset.range n, a i) + Q n = ∑' i, a i)
    (hQ : ∀ n, 0 < Q n)
    (hr : Tendsto (fun n => Q (n+1) / Q n) atTop (𝓝 1))
    (C : ℝ) (hh : ∀ᶠ n in atTop, Q (n/2) ≤ C * Q n)
    (ht : ∀ n, 0 ≤ T n) (hm : Antitone T) (hz : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.Ico (n/2) n, a i * T (n-(i+1))) / Q n)
      atTop (𝓝 0) := by
  have bound (i j n b : ℕ) (hij : i ≤ j) (h : j+b ≤ n) :
      (∑ k ∈ Finset.Ico i j, a k * T (n-(k+1))) ≤ (Q i-Q j) * T b := by
    rw [← tail_interval hp hij, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have := (Finset.mem_Ico.mp hk).2
    exact mul_le_mul_of_nonneg_left (hm (by omega)) (ha k)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le (div_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha _) (ht _)) (hQ n).le)
  intro ε hε
  have hsmall : Tendsto (fun b => C * T b) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul C
  obtain ⟨b, hb⟩ := (hsmall.eventually (gt_mem_nhds hε)).exists
  have near : Tendsto (fun n => C * T b + (Q (n-b) / Q n - 1) * T 0)
      atTop (𝓝 (C * T b)) := by
    simpa only [sub_self, zero_mul, add_zero] using
      (((ratio_shift hQ hr b).sub_const 1).mul_const (T 0)).const_add (C * T b)
  filter_upwards [hh, eventually_ge_atTop (2*b), near.eventually (gt_mem_nhds hb)] with n hn hnb hnear
  refine lt_of_le_of_lt ?_ hnear
  rw [div_le_iff₀ (hQ n), ← Finset.sum_Ico_consecutive _
    (show n/2 ≤ n-b by omega) (show n-b ≤ n by omega)]
  have left := bound (n/2) (n-b) n b (by omega) (by omega)
  have right := bound (n-b) n n 0 (by omega) (by omega)
  refine (add_le_add (left.trans (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (hQ (n-b)).le).trans hn) (ht b))) right).trans ?_
  exact le_of_eq (by field_simp [(hQ n).ne'])

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
