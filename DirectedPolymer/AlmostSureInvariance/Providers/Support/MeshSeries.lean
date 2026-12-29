module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic
public import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

lemma meshSeries {g : ℕ → ℝ≥0∞} {a C : ℝ} (hC : 0 ≤ C) {k : ℕ}
    (hk : 1 < (k : ℝ) * a)
    (hg : ∀ m : ℕ+, g (m : ℕ) ≤ ENNReal.ofReal (C * Real.rpow (m : ℝ) (-a))) :
    (∑' n : ℕ, g ((n + 1)^k)) < ∞ := by
  let d := (k : ℝ) * -a
  have hD : d < -1 := by unfold d; linarith
  have hs : Summable (fun n : ℕ => C * ((↑(n + 1 : ℕ) : ℝ) ^ d)) :=
    ((Real.summable_nat_rpow.mpr hD).comp_injective Nat.succ_injective).mul_left C
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
    show g ((n + 1)^k) ≤ ENNReal.ofReal (C * ((↑(n + 1 : ℕ) : ℝ) ^ d)) from ?_) ?_
  · unfold d
    rw [Real.rpow_natCast_mul (by positivity), ← Nat.cast_pow]
    exact hg ⟨(n+1)^k,by positivity⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_lt_top

lemma meshSeriesTwo {g : ℕ → ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hg : ∀ n : ℕ, g n ≤ ENNReal.ofReal
      (C * ↑((n + 1)^k) / Real.sqrt ↑((n + 1)^(2*k+4)))) :
    (∑' n : ℕ, g n) < ∞ := by
  have hs : Summable (fun n : ℕ => C * (1 / (↑(n+1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
      Nat.succ_injective).mul_left C
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hg) ?_
  have hh (n : ℕ) : C * (↑((n + 1)^k) : ℝ) / Real.sqrt ↑((n + 1)^(2*k+4)) =
      C * (1 / (↑(n+1 : ℕ) : ℝ) ^ 2) := by
    rw [show 2*k+4 = (k+2)*2 by omega, Nat.cast_pow, Nat.cast_pow, pow_mul,
      Real.sqrt_sq (by positivity),pow_add]
    field_simp
  simp_rw [hh]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_lt_top

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
