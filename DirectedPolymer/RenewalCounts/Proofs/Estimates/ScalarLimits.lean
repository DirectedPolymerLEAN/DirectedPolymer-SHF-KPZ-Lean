module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import DirectedPolymer.RenewalCounts.Proofs.Estimates.StretchedExponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Adapted from the author’s independently reviewed Path Overlap renewal-decay
formalization (6 December 2026). Source and implementation credit are recorded
in docs/SOURCES.md.
No paper module is imported.

 The exponent choices, integer thresholds and scalar limits in renewal decay. -/

open Filter

namespace DirectedPolymer.Internal.RenewalCounts.Estimates
public section

theorem positive_horizon_tendsto :
    Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact h.comp tendsto_PNat_val_atTop_atTop

theorem exists_decay_exponents (δ₁ δ₂ : ℝ)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < 1) :
    ∃ δ₃ q : ℝ, δ₁ < δ₃ ∧ δ₃ < δ₂ ∧ 0 < q ∧ q < 1 ∧
      1 - δ₂ + δ₃ - q < 0 := by
  obtain ⟨δ₃, hδ₁₃, hδ₃₂⟩ := exists_between hδ₁₂
  have he : 1 + δ₃ - δ₂ < 1 := by linarith only [hδ₃₂]
  obtain ⟨q, hq, hq1⟩ := exists_between he
  refine ⟨δ₃, q, hδ₁₃, hδ₃₂, ?_, hq1, ?_⟩
  · linarith only [hq, hδ₁₃, hδ₁, hδ₂]
  · linarith only [hq]

theorem eventually_count_threshold (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ+ in atTop,
      0 < ⌊(n : ℝ) ^ δ⌋₊ ∧
      ⌊(n : ℝ) ^ δ⌋₊ ≤ (n : ℕ) ∧
      (⌊(n : ℝ) ^ δ⌋₊ : ℝ) ≤ (n : ℝ) ^ δ ∧
      (n : ℝ) ^ δ / 2 ≤ (⌊(n : ℝ) ^ δ⌋₊ : ℝ) := by
  have htop := (tendsto_rpow_atTop hδ0).comp positive_horizon_tendsto
  filter_upwards [htop.eventually (eventually_ge_atTop (2 : ℝ))] with n h2
  dsimp only [Function.comp_apply] at h2
  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt n.pos
  have hle : (n : ℝ) ^ δ ≤ (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1.le
      _ = _ := Real.rpow_one _
  refine ⟨Nat.floor_pos.mpr (by linarith only [h2]),
    Nat.floor_le_of_le hle, Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _), ?_⟩
  have hf := Nat.lt_floor_add_one ((n : ℝ) ^ δ)
  linarith only [h2, hf]

theorem weighted_stretched_exponential_tendsto (u v w : ℝ)
    (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun n : ℕ+ => (n : ℝ) ^ u * Real.exp (-v * (n : ℝ) ^ w))
      atTop (nhds 0) := by
  simpa only [Function.comp_def] using
    (tendsto_rpow_mul_exp_neg_rpow v w u hv hw).comp positive_horizon_tendsto

theorem weighted_threshold_polynomial_tendsto (B u δ q : ℝ)
    (hB : 0 ≤ B) (he : u + δ - q < 0) :
    Tendsto
      (fun n : ℕ+ => (n : ℝ) ^ u *
        ((⌊(n : ℝ) ^ δ⌋₊ : ℝ) * B * (n : ℝ) ^ (-q)))
      atTop (nhds 0) := by
  have hepos : 0 < -(u + δ - q) := neg_pos.mpr he
  have hpow : Tendsto (fun n : ℕ+ => (n : ℝ) ^ (u + δ - q)) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hepos).comp positive_horizon_tendsto
  have hlim : Tendsto (fun n : ℕ+ => B * (n : ℝ) ^ (u + δ - q)) atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul B
  apply squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
  have hN : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hf : (⌊(n : ℝ) ^ δ⌋₊ : ℝ) ≤ (n : ℝ) ^ δ :=
    Nat.floor_le (Real.rpow_nonneg hN.le _)
  calc
    _ ≤ (n : ℝ) ^ u * ((n : ℝ) ^ δ * B * (n : ℝ) ^ (-q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hB)
          (Real.rpow_nonneg hN.le _)) (Real.rpow_nonneg hN.le _)
    _ = B * (n : ℝ) ^ (u + δ - q) := by
      calc
        _ = B * (((n : ℝ) ^ u * (n : ℝ) ^ δ) * (n : ℝ) ^ (-q)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hN, ← Real.rpow_add hN, sub_eq_add_neg]

theorem weighted_threshold_exponential_tendsto (u c δ₁ δ₃ : ℝ)
    (hc : 0 < c) (hδ0 : 0 < δ₃) (hδ1 : δ₃ < 1) (hdiff : δ₁ < δ₃) :
    Tendsto
      (fun n : ℕ+ => (n : ℝ) ^ u *
        Real.exp (-(c * (n : ℝ) ^ (-δ₁)) * (⌊(n : ℝ) ^ δ₃⌋₊ : ℝ)))
      atTop (nhds 0) := by
  have hlim := weighted_stretched_exponential_tendsto u (c / 2) (δ₃ - δ₁)
    (half_pos hc) (sub_pos.mpr hdiff)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity)) ?_ hlim
  filter_upwards [eventually_count_threshold δ₃ hδ0 hδ1] with n hNfloor
  have hN : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN.le _)
  apply Real.exp_le_exp.mpr
  have hprod := mul_le_mul_of_nonneg_left hNfloor.2.2.2
    (mul_nonneg hc.le (Real.rpow_nonneg hN.le (-δ₁)))
  have heq : (c * (n : ℝ) ^ (-δ₁)) * ((n : ℝ) ^ δ₃ / 2) =
      (c / 2) * (n : ℝ) ^ (δ₃ - δ₁) := by
    calc
      _ = (c / 2) * ((n : ℝ) ^ (-δ₁) * (n : ℝ) ^ δ₃) := by ring
      _ = _ := by
        rw [← Real.rpow_add hN]
        congr 2
        ring
  rw [heq] at hprod
  linarith only [hprod]

theorem weighted_threshold_bound_tendsto (B c δ₁ δ₂ δ₃ q : ℝ)
    (hB : 0 ≤ B) (hc : 0 < c) (hδ0 : 0 < δ₃) (hδ1 : δ₃ < 1)
    (hdiff : δ₁ < δ₃) (he : 1 - δ₂ + δ₃ - q < 0) :
    Tendsto
      (fun n : ℕ+ => (n : ℝ) ^ (1 - δ₂) *
        ((⌊(n : ℝ) ^ δ₃⌋₊ : ℝ) * B * (n : ℝ) ^ (-q) +
          Real.exp (-(c * (n : ℝ) ^ (-δ₁)) * (⌊(n : ℝ) ^ δ₃⌋₊ : ℝ))))
      atTop (nhds 0) := by
  have h := (weighted_threshold_polynomial_tendsto B (1 - δ₂) δ₃ q hB he).add
    (weighted_threshold_exponential_tendsto (1 - δ₂) c δ₁ δ₃ hc hδ0 hδ1 hdiff)
  simpa only [mul_add, zero_add] using h

end
end DirectedPolymer.Internal.RenewalCounts.Estimates
