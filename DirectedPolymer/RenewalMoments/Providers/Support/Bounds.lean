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

public import DirectedPolymer.RenewalMoments.Providers.Support.Renewal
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
variable {u : ℕ → ℝ} {t : ℕ} {v : ℝ}

theorem restrict {s : ℕ} (h : s ≤ t) {P : ℕ → Prop} (H : ∀ i ∈ Icc 1 t, P i) :
    ∀ i ∈ Icc 1 s, P i :=
  fun i hi => H i (Icc_subset_Icc le_rfl h hi)

theorem mass_nn (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v) {i : ℕ}
    (hi : i ≤ t) : 0 ≤ mass u v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i = 0
    · simp [h]
    rw [recurrence u v (show 1 ≤ i by omega)]
    refine sum_nonneg fun r hr => mul_nonneg (mul_nonneg hv (restrict hi hu r hr)) ?_
    have := mem_Icc.mp hr
    exact ih _ (by omega) (by omega)

theorem total_mono (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ t) : total u v i ≤ total u v j := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) ?_
  exact fun k hk _ => mass_nn hu hv (le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) hj)

theorem total_ge (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    {i : ℕ} (hi : i ≤ t) : 1 ≤ total u v i := by
  simpa using total_mono hu hv (Nat.zero_le i) hi

theorem total_nn (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v)
    {i : ℕ} (hi : i ≤ t) : 0 ≤ total u v i := le_trans zero_le_one (total_ge hu hv hi)

theorem ps_mono (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) {i j : ℕ} (h : i ≤ j) (hj : j ≤ t) :
    partialSum u i ≤ partialSum u j :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) fun k hk _ => restrict hj hu k hk

theorem mass_ge (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v) {i : ℕ}
    (hi : i ∈ Icc 1 t) : v * u i ≤ mass u v i := by
  obtain ⟨h,h'⟩ := mem_Icc.mp hi
  rw [recurrence u v h]
  have hh := single_le_sum (f := fun r => v * u r * mass u v (i-r))
    (fun r hr => mul_nonneg (mul_nonneg hv (restrict h' hu r hr))
      (mass_nn hu hv (le_trans (Nat.sub_le _ _) h'))) (mem_Icc.mpr ⟨h, le_rfl⟩)
  simpa using hh

open PowerSeries

theorem triangle (u : ℕ → ℝ) (v : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ r ∈ Icc 1 t, ∑ i ∈ range (t-r+1), mass u v i * mass u v (t-r-i)) =
    ∑ i ∈ range t, mass u v i * total u v (t-1-i) := by
  let G := PowerSeries.mk (fun _ => (1 : ℝ))
  let F := PowerSeries.mk (mass u v)
  have h (j : ℕ) : coeff j (F * G) = total u v j := by
    simp [coeffProduct, F, G, total]
  have hc (j : ℕ) : coeff j (F * F) =
      ∑ i ∈ range (j+1), mass u v i * mass u v (j-i) := by
    simp [coeffProduct, F]
  have e := congrArg (coeff (t-1)) (mul_assoc F F G)
  rw [coeffProduct (F*F), coeffProduct F, Nat.sub_add_cancel ht] at e
  simp only [h, hc, G, coeff_mk, mul_one] at e
  rw [shiftSum]
  simp only [← Nat.sub_sub, show ∀ i : ℕ, t-i-1 = t-1-i from fun i => by omega]
  rw [sum_range_reflect (fun j => ∑ i ∈ range (j+1), mass u v i * mass u v (j-i)) t]
  simpa only [F, coeff_mk] using e

theorem square_bounds (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v) (ht : 1 ≤ t) :
    let a := ∑ r ∈ Icc 1 t, ∑ i ∈ range (t-r+1), mass u v i * mass u v (t-r-i)
    total u v ((t-1)/2) ^ 2 ≤ a ∧ a ≤ total u v (t-1) ^ 2 := by
  dsimp only
  rw [triangle u v ht]
  constructor
  · let j := (t-1)/2
    change total u v j ^ 2 ≤ _
    rw [sq, show total u v j = ∑ i ∈ range (j+1), mass u v i from rfl, sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show j+1 ≤ t by unfold j; omega))
      (fun i hi _ => mul_nonneg (mass_nn hu hv (le_of_lt (mem_range.mp hi)))
        (total_nn hu hv (show t-1-i ≤ t by omega))))
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (total_mono hu hv ?_ (by omega)) (mass_nn hu hv ?_)
    all_goals have := mem_range.mp hi; unfold j at *; omega
  · rw [sq]
    conv_rhs => lhs; unfold total; rw [Nat.sub_add_cancel ht]
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (total_mono hu hv (Nat.sub_le _ _) (Nat.sub_le _ _))
      (mass_nn hu hv (le_of_lt (mem_range.mp hi)))

theorem time_bounds (hu : ∀ r ∈ Icc 1 t, 0 ≤ u r) (hv : 0 ≤ v) (ht : 1 ≤ t) :
    (∀ c : ℝ, (∀ r ∈ Icc 1 t, c ≤ (r : ℝ) * u r) →
      c * v * total u v ((t-1)/2) ^ 2 ≤ (t : ℝ) * mass u v t) ∧
    (∀ C : ℝ, (∀ r ∈ Icc 1 t, (r : ℝ) * u r ≤ C) →
      (t : ℝ) * mass u v t ≤ C * v * total u v (t-1) ^ 2) := by
  let f := fun r : ℕ => ∑ i ∈ range (t-r+1), mass u v i * mass u v (t-r-i)
  have hf (r : ℕ) : 0 ≤ f r := by
    refine sum_nonneg fun i hi => mul_nonneg (mass_nn hu hv ?_) (mass_nn hu hv ?_)
    all_goals have := mem_range.mp hi; omega
  obtain ⟨hl,hh⟩ := square_bounds hu hv ht
  constructor
  · intro c hc
    by_cases h : 0 ≤ c
    · apply le_trans (mul_le_mul_of_nonneg_left hl (mul_nonneg h hv))
      rw [marked, mul_comm c, mul_assoc, mul_sum _ _ c]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_right (hc r hr) (hf r)) hv
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hv) (sq_nonneg _))
      (mul_nonneg (by positivity) (mass_nn hu hv le_rfl))
  · intro C hC
    have h := mem_Icc.mpr (show 1 ≤ t ∧ t ≤ t from ⟨ht,le_rfl⟩)
    have h0 := le_trans (mul_nonneg (Nat.cast_nonneg t) (hu t h)) (hC t h)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (mul_nonneg h0 hv))
    rw [marked, mul_comm C, mul_assoc, mul_sum _ _ C]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_right (hC r hr) (hf r)) hv

end
end DirectedPolymer.Internal.RenewalMoments
