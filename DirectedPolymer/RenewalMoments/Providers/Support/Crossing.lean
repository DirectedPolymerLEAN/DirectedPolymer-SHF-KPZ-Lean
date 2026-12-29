module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Floor.Ring

public import DirectedPolymer.RenewalMoments.Providers.Support.Bounds
public import DirectedPolymer.RenewalMoments.Providers.Support.Harmonic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uΩ
namespace DirectedPolymer.Internal.RenewalMoments
public section

open Finset
variable {u : ℕ → ℝ} {v C : ℝ} {s t : ℕ}

theorem tailTotal (u : ℕ → ℝ) (v : ℝ) (h : s ≤ t) :
    total u v t - total u v s = ∑ k ∈ Icc (s+1) t, mass u v k := by
  unfold total
  rw [fromZero, fromZero, ← splitSum (mass u v) h]
  ring

theorem identity (u : ℕ → ℝ) (v : ℝ) (t : ℕ) :
    1 - (1-v * partialSum u t) * total u v t =
      v * ∑ r ∈ Icc 1 t, u r * (total u v t - total u v (t-r)) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, partialSum]
  linear_combination -(total_eq u v t)

theorem crossing_nn (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v) :
    0 ≤ 1 - (1-v * partialSum u t) * total u v t := by
  rw [identity]
  exact mul_nonneg hv (sum_nonneg fun r hr => mul_nonneg (hu r hr)
    (sub_nonneg.mpr (total_mono hu hv (Nat.sub_le _ _) le_rfl)))

theorem crossing_lo (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    {I : Finset ℕ} (hI : I ⊆ Icc 1 t) :
    v^2 * (∑ r ∈ I, u r * (partialSum u t - partialSum u (t-r))) ≤
      v * ∑ r ∈ I, u r * (total u v t - total u v (t-r)) := by
  rw [sq, mul_assoc, mul_sum]
  apply mul_le_mul_of_nonneg_left _ hv
  refine sum_le_sum fun r hr => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hu _ (hI hr))
  unfold partialSum
  rw [← splitSum u (Nat.sub_le t r), add_sub_cancel_left, mul_sum, tailTotal _ _ (Nat.sub_le t r)]
  exact sum_le_sum fun i hi => mass_ge hu hv (Icc_subset_Icc (by omega) le_rfl hi)

theorem mass_bound (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (hC : ∀ r ∈ Icc 1 t, (r : ℝ)*u r ≤ C) {k : ℕ} (hk : k ∈ Icc 1 t) :
    mass u v k ≤ C * v * total u v (t-1)^2 * (1/(k : ℝ)) := by
  obtain ⟨h0,h1⟩ := mem_Icc.mp hk
  have hc := le_trans (mul_nonneg (Nat.cast_nonneg k) (hu k hk)) (hC k hk)
  have h := (time_bounds (restrict h1 hu) hv h0).2 C (restrict h1 hC)
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (total_nn hu hv (by omega)) (total_mono hu hv (by omega) (by omega)) 2)
    (mul_nonneg hc hv))

theorem gap_bound (hC : ∀ r ∈ Icc 1 t, (r : ℝ)*u r ≤ C) {r : ℕ} (hr : r ∈ Icc 1 t) :
    u r ≤ C * (1/(r : ℝ)) := by
  have := (mem_Icc.mp hr).1
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity), mul_comm]
  exact hC _ hr

theorem crossing_hi (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    {I : Finset ℕ} (hI : I ⊆ Icc 1 t) (hC : ∀ r ∈ Icc 1 t, (r : ℝ)*u r ≤ C) :
    v * (∑ r ∈ I, u r * (total u v t - total u v (t-r))) ≤
      (C * v * total u v (t-1))^2 *
        ∑ r ∈ I, (1/(r : ℝ)) * ∑ k ∈ Icc (t-r+1) t, 1/(k : ℝ) := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' := hI hr
  have h := total_mono hu hv (Nat.sub_le t r) le_rfl
  have hs : total u v t - total u v (t-r) ≤ C*v*total u v (t-1)^2 *
      ∑ k ∈ Icc (t-r+1) t, 1/(k : ℝ) := by
    rw [tailTotal _ _ (Nat.sub_le t r), mul_sum]
    exact sum_le_sum fun i hi => mass_bound hu hv hC (Icc_subset_Icc (by omega) le_rfl hi)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul (gap_bound hC hr') hs (sub_nonneg.mpr h) ((hu _ hr').trans (gap_bound hC hr'))) hv
  exact hh.trans_eq (by ring)

theorem harmonic_bound (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (hC : ∀ r ∈ Icc 1 t, (r : ℝ)*u r ≤ C) :
    1 - (1-v * partialSum u t) * total u v t ≤
      (C * v * total u v t)^2 * ∑ r ∈ Icc 1 t, 1/(r : ℝ)^2 := by
  rw [identity]
  have h := crossing_hi hu hv (Finset.Subset.refl _) hC
  rw [crossingHarmonic] at h
  apply h.trans
  rw [mul_pow, mul_pow (C*v) (total u v t)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (total_nn hu hv (Nat.sub_le _ _))
      (total_mono hu hv (Nat.sub_le _ _) le_rfl) 2) (sq_nonneg _)) (by positivity)

end
end DirectedPolymer.Internal.RenewalMoments
