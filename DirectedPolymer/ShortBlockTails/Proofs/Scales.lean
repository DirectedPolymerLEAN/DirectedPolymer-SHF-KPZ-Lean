module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem eventual_log_le_quarter_power (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1/4 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).def
    (inv_pos.mpr hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  exact (le_inv_mul_iff₀ hc).mp ((le_abs_self _).trans hn)

theorem tested_block_scale {n s : ℕ} {b ρ y : ℝ} (hn : 1 ≤ (n : ℝ))
    (hs : 0 < s) (hlen : 2 * (s : ℝ) ≤ (n : ℝ) ^ (1/4 : ℝ))
    (hlog : y * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1/4 : ℝ))
    (hρ : b * ρ = 1 / 2) :
    Real.exp (-((n / s : ℕ) : ℝ) * ((n : ℝ) ^ b) ^ (-ρ)) ≤ (n : ℝ) ^ (-y) := by
  have hpos : 0 < (n : ℝ) := by linarith
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have ht : (n : ℝ) ^ (1/4 : ℝ) ≤ (n : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ)/4 ≤ 1 by norm_num)
  have hsn : s ≤ n := by exact_mod_cast (show (s : ℝ) ≤ n by linarith)
  have hdiv : n ≤ n / s * (2 * s) := by
    have he := Nat.mod_add_div n s
    have h1 := Nat.mod_lt n hs
    have h2 := Nat.le_mul_of_pos_left s (Nat.div_pos hsn hs)
    rw [mul_comm s] at he
    rw [show n / s * (2 * s) = (n / s) * s + (n / s) * s by ring]
    omega
  have hdk : (n : ℝ) ≤ ((n / s : ℕ) : ℝ) * (2 * s) := by exact_mod_cast hdiv
  have hcount : (n : ℝ) ^ (3/4 : ℝ) ≤ ((n / s : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) ^ (1/4 : ℝ) by positivity)
    rw [← Real.rpow_add hpos, show (3:ℝ)/4 + 1/4 = 1 by norm_num, Real.rpow_one]
    exact hdk.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  rw [← Real.rpow_mul hpos.le, mul_neg, hρ, neg_mul, Real.rpow_def_of_pos hpos (-y)]
  apply Real.exp_le_exp.mpr
  rw [mul_neg, neg_le_neg_iff, mul_comm (Real.log _)]
  refine hlog.trans ?_
  calc
    _ = (n : ℝ) ^ (3/4 : ℝ) * (n : ℝ) ^ (-(1/2) : ℝ) := by
      rw [← Real.rpow_add hpos]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

theorem block_moment_scaling {n k : ℕ} {d : ℕ+} {Λ : Finset (LatticeSite d)}
    {a b δ x y θ r M E D W : ℝ}
    (hn : 1 ≤ (n : ℝ)) (hk : k ≤ n) (ht : 0 < θ) (ht1 : θ < 1)
    (hx : x * (1 - θ) = r + 1) (hy : y * θ = r + 1)
    (ha : a * δ = y + 1) (hb : b = 1 + (2 + a) * (d : ℕ) + x)
    (hM : 0 ≤ M)
    (hcard : (Λ.card : ℝ) ≤ ((n : ℝ) * (n * (n : ℝ)^a)) ^ (d : ℕ))
    (hE : E ≤ (n : ℝ) * (M / ((n : ℝ)^a)^δ)) (hE0 : 0 ≤ E)
    (hD : D ≤ (n : ℝ)^(-y)) (hD0 : 0 ≤ D)
    (hw : W ≤ ((k : ℝ) * Λ.card / (n : ℝ)^b) ^ (1-θ) + (E + D)^θ) :
    (n : ℝ)^r * W ≤ (1 + (M + 1)^θ) / n := by
  have hpos : 0 < (n : ℝ) := by linarith
  have hC : (Λ.card : ℝ) ≤ (n : ℝ) ^ ((2+a) * (d : ℕ)) := by
    rw [Real.rpow_mul hpos.le, Real.rpow_natCast, Real.rpow_add hpos, Real.rpow_two, sq, mul_assoc]
    exact hcard
  have hX : (k : ℝ) * Λ.card / (n : ℝ)^b ≤ (n : ℝ)^(-x) := by
    rw [div_le_iff₀ (by positivity), ← Real.rpow_add hpos,
      show -x + b = 1 + (2+a) * (d : ℕ) by linarith, Real.rpow_add hpos, Real.rpow_one]
    exact mul_le_mul (by exact_mod_cast hk) hC (by positivity) hpos.le
  have hY : E + D ≤ (M + 1) * (n : ℝ)^(-y) := by
    rw [add_mul, one_mul]
    refine add_le_add (hE.trans ?_) hD
    rw [← Real.rpow_mul hpos.le, ha, mul_div_assoc', div_le_iff₀ (by positivity),
      mul_assoc, ← Real.rpow_add hpos, show -y + (y+1) = 1 by ring, Real.rpow_one, mul_comm]
  have h := hw.trans (add_le_add
    (Real.rpow_le_rpow (by positivity) hX (by linarith : 0 ≤ 1-θ))
    (Real.rpow_le_rpow (by positivity) hY ht.le))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)^r)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, neg_mul, hx, neg_mul, hy,
    ← one_add_mul, mul_left_comm, ← Real.rpow_add hpos, show r + -(r+1) = -1 by ring,
    Real.rpow_neg_one, div_eq_mul_inv]

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
