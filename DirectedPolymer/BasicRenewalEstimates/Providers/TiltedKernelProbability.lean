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

theorem exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum : (
∀ (p : ℕ+ → ℝ) (b : ℝ) (hp : ∀ r, 0 ≤ p r)
  (hsum : Summable (fun r : ℕ+ => Real.exp (b * ((r : ℕ) : ℝ)) * p r))
  (hpos : 0 < ∑' r : ℕ+, Real.exp (b * ((r : ℕ) : ℝ)) * p r),
  (∀ r, 0 ≤ exponentiallyTiltedRenewalKernel p b hp hsum hpos r) ∧
  Summable (exponentiallyTiltedRenewalKernel p b hp hsum hpos) ∧
  (∑' r : ℕ+, exponentiallyTiltedRenewalKernel p b hp hsum hpos r) = 1
) :=
by
  intro p b hp hsum hpos
  constructor
  · intro r
    change 0 ≤ Real.exp (b * ((r : ℕ) : ℝ)) * p r /
      (∑' s : ℕ+, Real.exp (b * ((s : ℕ) : ℝ)) * p s)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hp r)) hpos.le
  constructor
  · exact hsum.div_const _
  · change (∑' r : ℕ+, Real.exp (b * ((r : ℕ) : ℝ)) * p r /
      (∑' s : ℕ+, Real.exp (b * ((s : ℕ) : ℝ)) * p s)) = 1
    rw [tsum_div_const, div_self hpos.ne']

end
end DirectedPolymer.Internal.BasicRenewal
