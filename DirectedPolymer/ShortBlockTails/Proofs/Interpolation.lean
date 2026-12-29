module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

/-- Multiply the endpoint and plane bounds by reciprocal powers before applying
the weighted arithmetic-geometric mean inequality. -/
theorem split_at_endpoint {V W A B q : ℝ} (hv : 0 ≤ V) (hle : V ≤ W)
    (hA : 0 < A) (hB : 0 < B) (hq : 0 < q) (hq1 : q < 1)
    (hAB : A ^ q * B ^ (1-q) = 1) :
    V ^ (q + 1/2 * (1-q)) ≤ A * V + B * W ^ (1/2 : ℝ) := by
  have hw := hv.trans hle
  have ht : 0 < 1-q := by linarith
  have hp : 0 < q + 1/2 * (1-q) := by linarith
  calc
    _ = V ^ q * (V ^ (1/2 : ℝ)) ^ (1-q) := by
      rw [Real.rpow_add' hv hp.ne', Real.rpow_mul hv]
    _ ≤ V ^ q * (W ^ (1/2 : ℝ)) ^ (1-q) := by gcongr
    _ = (A * V) ^ q * (B * W ^ (1/2 : ℝ)) ^ (1-q) := by
      rw [Real.mul_rpow hA.le hv, Real.mul_rpow hB.le (by positivity), mul_mul_mul_comm,
        hAB, one_mul]
    _ ≤ _ := (Real.geom_mean_le_arith_mean2_weighted hq.le ht.le (by positivity)
      (by positivity) (by ring)).trans
        (add_le_add (mul_le_of_le_one_left (by positivity) hq1.le)
          (mul_le_of_le_one_left (by positivity) (by linarith)))

theorem split_coefficients {X R α s L q : ℝ} (hx : 0 < X) (hr : 0 < R)
    (ha : α * L = s) (hq : L * (1-q) = q) :
    ((1 / X ^ 2) * R ^ α) ^ q * (X ^ (2 * L) * R ^ (-s)) ^ (1-q) = 1 := by
  rw [show 1 / X^2 = X ^ (-(2:ℝ)) by rw [Real.rpow_neg hx.le, Real.rpow_two, one_div],
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    mul_mul_mul_comm, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hx, ← Real.rpow_add hr,
    show -2*q + 2*L*(1-q) = 0 by rw [mul_assoc 2, hq]; ring,
    show α*q + -s*(1-q) = 0 by rw [← ha, neg_mul, mul_assoc, hq]; ring,
    Real.rpow_zero, Real.rpow_zero, one_mul]

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
