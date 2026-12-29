module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Adapted from the full-path overlap formalization, `RandomWalkBinomialBounds.lean`.
The changes concern the imports, namespace and index types.
See docs/SOURCES.md for the earlier proof. The library builds independently. -/

open scoped BigOperators
namespace DirectedPolymer.ReferenceWalkEstimates
public section

@[expose] noncomputable def normalizedCentralBinomial (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / 4 ^ n

theorem normalizedCentralBinomial_zero : normalizedCentralBinomial 0 = 1 := by
  norm_num [normalizedCentralBinomial, Nat.centralBinom]

theorem normalizedCentralBinomial_nonneg (n : ℕ) : 0 ≤ normalizedCentralBinomial n := by
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

theorem normalizedCentralBinomial_succ (n : ℕ) :
    normalizedCentralBinomial (n + 1) =
      normalizedCentralBinomial n * ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold normalizedCentralBinomial
  rw [pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hp : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  nlinarith only [h]

theorem normalizedCentralBinomial_sq_le (n : ℕ) :
    normalizedCentralBinomial n ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [normalizedCentralBinomial_zero]
  | succ n ih =>
    rw [normalizedCentralBinomial_succ, mul_pow]
    calc
      _ ≤ (1 / ((n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 :=
        mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : 0 < (n : ℝ) + 1 := by positivity
        have h2 : 0 < (n : ℝ) + 1 + 1 := by positivity
        field_simp
        nlinarith only [hn]

@[expose] noncomputable def binomialWeight (q : ℝ) (k m : ℕ) : ℝ :=
  (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k)

theorem binomialWeight_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k m : ℕ) :
    0 ≤ binomialWeight q k m :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
    (pow_nonneg (sub_nonneg.mpr hq1) _)


end
end DirectedPolymer.ReferenceWalkEstimates
