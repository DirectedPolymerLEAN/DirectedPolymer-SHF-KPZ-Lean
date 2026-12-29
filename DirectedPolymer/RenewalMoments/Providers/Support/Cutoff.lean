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

public import DirectedPolymer.RenewalMoments.Providers.Support.Crossing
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
variable {u : ℕ → ℝ} {v : ℝ} {s t : ℕ}

@[expose] noncomputable def cutoff (u : ℕ → ℝ) (v : ℝ) (s t : ℕ) : ℝ :=
  1 + v * ∑ r ∈ Icc (s+1) t, u r * total u v (t-r)

@[simp] theorem ps_zero (u : ℕ → ℝ) : partialSum u 0 = 0 := by simp [partialSum]

@[simp] theorem cutoff_zero (u : ℕ → ℝ) (v : ℝ) (t : ℕ) :
    cutoff u v 0 t = total u v t := (total_eq u v t).symm

@[simp] theorem cutoff_self (u : ℕ → ℝ) (v : ℝ) (t : ℕ) :
    cutoff u v t t = 1 := by simp [cutoff]

theorem ps_nn (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) : 0 ≤ partialSum u t :=
  sum_nonneg hu

theorem gap_pos (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (ht : v * partialSum u t < 1) (hs : s ≤ t) : 0 < 1-v * partialSum u s :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ps_mono hu hs le_rfl) hv) ht)

theorem cut_eq (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (ht : v * partialSum u t < 1) (hs : s ≤ t) :
    1 - (1-v * partialSum u t) / (1-v * partialSum u s) * cutoff u v s t =
      1 - (1-v * partialSum u t)*total u v t -
      (1-v * partialSum u t) / (1-v * partialSum u s)*v*
        ∑ r ∈ Icc 1 s, u r * (total u v t - total u v (t-r)) := by
  have hg := gap_pos hu hv ht hs
  have h : cutoff u v s t =
      total u v t - v * ∑ r ∈ Icc 1 s, u r * total u v (t-r) := by
    have e := total_eq u v t
    rw [← splitSum _ hs] at e
    unfold cutoff
    linarith
  rw [h]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [show (∑ r ∈ Icc 1 s, u r) = partialSum u s from rfl]
  field_simp
  ring

theorem cut_le (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (ht : v * partialSum u t < 1) (hs : s ≤ t) {k : ℕ} (hk : k ≤ s) :
    1 - (1-v * partialSum u t) / (1-v * partialSum u s)*cutoff u v s t ≤
      1 - (1-v * partialSum u t) / (1-v * partialSum u k)*cutoff u v k t := by
  rw [cut_eq hu hv ht hs, cut_eq hu hv ht (hk.trans hs)]
  have h (r : ℕ) (hr : r ∈ Icc 1 s) : 0 ≤ u r * (total u v t - total u v (t-r)) :=
    mul_nonneg (restrict hs hu _ hr) (sub_nonneg.mpr (total_mono hu hv (Nat.sub_le _ _) le_rfl))
  apply sub_le_sub_left
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (sub_pos.mpr ht).le (gap_pos hu hv ht hs)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (ps_mono hu hk hs) hv) _)) hv)
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hk) (fun i hi _ => h i hi))
    (sum_nonneg (restrict hk h)) (mul_nonneg
      (div_nonneg (sub_pos.mpr ht).le (gap_pos hu hv ht hs).le) hv)

theorem cut_between (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (ht : v * partialSum u t < 1) (hs : s ≤ t) :
    0 ≤ 1 - (1-v * partialSum u t) / (1-v * partialSum u s)*cutoff u v s t ∧
    1 - (1-v * partialSum u t) / (1-v * partialSum u s)*cutoff u v s t ≤
      1-(1-v * partialSum u t)*total u v t := by
  constructor
  · simpa [div_self (sub_pos.mpr ht).ne'] using cut_le hu hv ht le_rfl hs
  · simpa using cut_le hu hv ht hs (Nat.zero_le _)

theorem total_upper (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (ht : v * partialSum u t < 1) :
    total u v t ≤ 1/(1-v*partialSum u t) := by
  rw [le_div_iff₀ (sub_pos.mpr ht), mul_comm]
  exact sub_nonneg.mp (crossing_nn hu hv)

theorem ordinary_bound (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    (ht : v * partialSum u t < 1) {C : ℝ} (hC : ∀ r ∈ Icc 1 t, (r : ℝ)*u r ≤ C) :
    1-(1-v * partialSum u t)*total u v t ≤
      min 1 ((∑ r ∈ Icc 1 t, 1/(r : ℝ)^2)*(C*v/(1-v*partialSum u t))^2) := by
  refine le_min (sub_le_self _ (mul_nonneg (sub_pos.mpr ht).le (total_nn hu hv le_rfl))) ?_
  apply (harmonic_bound hu hv hC).trans
  rw [mul_comm, mul_pow, div_eq_mul_one_div (C*v), mul_pow (C*v) (1 / _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (total_nn hu hv le_rfl) (total_upper hu hv ht) 2)
    (sq_nonneg _)) (by positivity)

end
end DirectedPolymer.Internal.RenewalMoments
