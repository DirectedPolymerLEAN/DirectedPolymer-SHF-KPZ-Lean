module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter Topology
open scoped BigOperators
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

/-- A uniform bound is proved first. Each subsequent use of the recursion
shrinks the eventual upper bound by another factor of θ. -/
private theorem shrink (e δ : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hz : Tendsto δ atTop (𝓝 0))
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hs : ∀ᶠ n in atTop, ∀ B : ℝ, 0 ≤ B →
      (∀ k, n/2 ≤ k → k < n → e k ≤ B) → e n ≤ δ n + θ * B) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.and (hz.eventually (gt_mem_nhds zero_lt_one)))
  let M := (∑ i ∈ Finset.range N, e i) + (1 - θ)⁻¹
  have hpos := sub_pos.mpr h1
  have hsum := Finset.sum_nonneg (s := Finset.range N) fun i _ => he i
  have hi : (1-θ)⁻¹ ≤ M := le_add_of_nonneg_left hsum
  have hM : 0 ≤ M := (inv_nonneg.mpr hpos.le).trans hi
  have all_le (n : ℕ) : e n ≤ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · exact (Finset.single_le_sum (f := e) (fun i _ => he i)
          (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_right (inv_nonneg.mpr hpos.le))
      have hc := hN n (le_of_not_gt hn)
      apply (hc.1 M hM (fun k _ hk => ih k hk)).trans
      have hm := mul_le_mul_of_nonneg_left hi hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hm
      linarith only [hm, hc.2]
  have better (k : ℕ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, e n ≤ θ ^ k * M + ε := by
    induction k with
    | zero =>
      intro ε hε
      rw [pow_zero, one_mul]
      exact Eventually.of_forall fun n => (all_le n).trans (le_add_of_nonneg_right hε.le)
    | succ k ih =>
      intro ε hε
      obtain ⟨b, hb⟩ := eventually_atTop.1 (ih (ε/2) (half_pos hε))
      filter_upwards [hs, hz.eventually (gt_mem_nhds (half_pos hε)),
        eventually_ge_atTop (2*b)] with n hstep hd hn
      apply (hstep _ (add_nonneg (mul_nonneg (pow_nonneg h0 k) hM) (half_pos hε).le)
        (fun j hj _ => hb j (by omega))).trans
      rw [pow_succ', mul_assoc, mul_add]
      linarith only [hd, mul_le_mul_of_nonneg_right h1.le (half_pos hε).le]
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n => hx.trans_le (he n), ?_⟩
  intro ε hε
  have van : Tendsto (fun k : ℕ => θ^k * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const M
  obtain ⟨k, hk⟩ := (van.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [better k (ε/2) (half_pos hε)] with n hn
  linarith only [hk, hn]

theorem contract (X B : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (H L ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hL : L = H + ρ * L)
    (hc : ∀ n i, 0 ≤ c n i)
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range (n/2), c n i) atTop (𝓝 ρ))
    (hb : Tendsto B atTop (𝓝 0))
    (hx : ∀ n, X n = H + B n +
      ∑ i ∈ Finset.range (n/2), c n i * X (n-(i+1))) :
    Tendsto X atTop (𝓝 L) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_between h1
  let A := fun n => ∑ i ∈ Finset.range (n/2), c n i
  let d := fun n => B n + (A n - ρ) * L
  have hd : Tendsto (fun n => |d n|) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul, add_zero, abs_zero] using
      (hb.add ((ha.sub_const ρ).mul_const L)).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply shrink _ _ (fun _ => abs_nonneg _) hd θ (h0.trans hθ.le) hθ'
  filter_upwards [ha.eventually (gt_mem_nhds hθ)] with n hn M hM hprev
  have heq : X n - L = d n + ∑ i ∈ Finset.range (n/2), c n i * (X (n-(i+1))-L) := by
    simp only [d, A, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith only [hx n, hL]
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.le hM)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have := Finset.mem_range.mp hi
  rw [abs_mul, abs_of_nonneg (hc n i)]
  exact mul_le_mul_of_nonneg_left (hprev _ (by omega) (by omega)) (hc n i)

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
