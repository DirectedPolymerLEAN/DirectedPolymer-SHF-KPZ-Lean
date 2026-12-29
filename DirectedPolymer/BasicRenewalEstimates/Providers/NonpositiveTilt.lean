module

public import DirectedPolymer.Renewal.ExponentiallyTiltedRenewalKernel
import Mathlib.Tactic

/-!
Adapted from Google DeepMind formal-papers / PaperLib, Apache-2.0,
commit91adefe6461210c45db016e24d90cbff62062886, DiscreteTilt.lean.
The adaptation uses positive gap lengths and the explicit finite-positive domain;
the normalization theorem permits any admissible real exponential parameter.
See docs/SOURCES.md for the license and the original Lean file.
-/

open scoped BigOperators
namespace DirectedPolymer.Internal.BasicRenewal
public section

theorem summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos : (
∀ (p : ℕ+ → ℝ), (∀ r, 0 ≤ p r) → Summable p → (0 < ∑' r : ℕ+, p r) →
  ∀ (b : ℝ), b ≤ 0 →
    Summable (fun r : ℕ+ => Real.exp (b * ((r : ℕ) : ℝ)) * p r) ∧
    0 < ∑' r : ℕ+, Real.exp (b * ((r : ℕ) : ℝ)) * p r
) :=
by
  intro p hp hsum hpos b hb
  have ht : Summable (fun r : ℕ+ => Real.exp (b * ((r : ℕ) : ℝ)) * p r) :=
    Summable.of_nonneg_of_le
      (fun r => mul_nonneg (Real.exp_pos _).le (hp r))
      (fun r => by
        have he : Real.exp (b * ((r : ℕ) : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg _))
        exact (mul_le_mul_of_nonneg_right he (hp r)).trans_eq (one_mul _)) hsum
  refine ⟨ht, ?_⟩
  have hex : ∃ r, 0 < p r := by
    by_contra! hle
    have hz : p = 0 := funext (fun r => le_antisymm (hle r) (hp r))
    exact hpos.ne' (hz ▸ tsum_zero)
  obtain ⟨r, hr⟩ := hex
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr)
    (ht.le_tsum r (fun s _ => mul_nonneg (Real.exp_pos _).le (hp s)))

end
end DirectedPolymer.Internal.BasicRenewal
