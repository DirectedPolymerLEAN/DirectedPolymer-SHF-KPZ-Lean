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

public import DirectedPolymer.Frozen.RenewalEquations.Self
public import DirectedPolymer.Frozen.RenewalEquations.LastGap
public import Mathlib.RingTheory.PowerSeries.Derivative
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

@[expose] noncomputable def mass (u : ℕ → ℝ) (v : ℝ) (t : ℕ) : ℝ :=
  renewalMassFunction (fun _ r => v * u (r : ℕ)) 0 t (Nat.zero_le t)

@[expose] noncomputable def total (u : ℕ → ℝ) (v : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (t+1), mass u v i

@[expose] noncomputable def partialSum (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 t, u r

theorem splitSum (f : ℕ → ℝ) {s t : ℕ} (h : s ≤ t) :
    (∑ r ∈ Icc 1 s, f r) + ∑ r ∈ Icc (s+1) t, f r = ∑ r ∈ Icc 1 t, f r := by
  rw [← sum_union (by simp [Finset.disjoint_left]; omega)]
  congr 1
  ext r
  simp only [mem_union, mem_Icc]
  omega

theorem fromZero (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), f i = f 0 + ∑ i ∈ Icc 1 n, f i := by
  rw [← sum_range_add_sum_Ico f (show 1 ≤ n+1 by omega), sum_range_one]
  congr 2


theorem shiftSum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i+1) := by
  have h := fromZero f n
  rw [sum_range_succ', add_comm] at h
  exact (add_left_cancel h).symm

@[simp] theorem mass_zero (u : ℕ → ℝ) (v : ℝ) : mass u v 0 = 1 :=
  renewalMassFunction_self _ _

@[simp] theorem total_zero (u : ℕ → ℝ) (v : ℝ) : total u v 0 = 1 := by
  simp [total]

theorem recurrence (u : ℕ → ℝ) (v : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    mass u v t = ∑ r ∈ Icc 1 t, v * u r * mass u v (t-r) := by
  rw [shiftSum, ← sum_range_reflect (fun i => v * u (i+1) * mass u v (t-(i+1))) t,
    ← Fin.sum_univ_eq_sum_range]
  unfold mass
  rw [renewalMassFunction_eq_sum_last_gap _ _ _ _ ht]
  simp only [Nat.sub_zero, Nat.zero_add]
  refine sum_congr rfl fun i _ => ?_
  have := i.isLt
  rw [show t - 1 - i.val + 1 = t - i.val by omega,
    show t - (t - i.val) = i.val by omega, mul_comm]
  rfl

open PowerSeries

theorem coeffProduct (f g : PowerSeries ℝ) (n : ℕ) :
    coeff n (f * g) = ∑ i ∈ range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g)]

theorem series_eq (u : ℕ → ℝ) (v : ℝ) :
    let F := PowerSeries.mk (mass u v)
    let K := PowerSeries.mk (fun i => if i = 0 then 0 else v * u i)
    F = 1 + K * F := by
  intro F K
  ext t
  rw [map_add, coeff_one, coeffProduct, fromZero]
  simp only [K, F, coeff_mk, ite_true, zero_mul, zero_add]
  by_cases ht : t = 0
  · simp [ht]
  rw [ite_eq_right ht, zero_add, recurrence u v (show 1 ≤ t by omega)]
  exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_gt (mem_Icc.mp hi).1)]

theorem total_eq (u : ℕ → ℝ) (v : ℝ) (t : ℕ) :
    total u v t = 1 + v * ∑ r ∈ Icc 1 t, u r * total u v (t-r) := by
  let G := PowerSeries.mk (fun _ => (1 : ℝ))
  let F := PowerSeries.mk (mass u v)
  let K := PowerSeries.mk (fun i => if i = 0 then 0 else v * u i)
  have h (j : ℕ) : coeff j (F * G) = total u v j := by
    simp [coeffProduct, F, G, total]
  have he : F * G = G + K * (F * G) := by
    have eq : F = 1 + K * F := series_eq u v
    linear_combination G * eq
  rw [← h, he, map_add, coeffProduct K, fromZero, mul_sum]
  simp only [h, G, K, coeff_mk, ite_true, zero_mul, zero_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (ne_of_gt (mem_Icc.mp hi).1), mul_assoc]

theorem marked (u : ℕ → ℝ) (v : ℝ) (t : ℕ) :
    (t : ℝ) * mass u v t =
    v * ∑ r ∈ Icc 1 t, (r : ℝ) * u r * ∑ i ∈ range (t-r+1),
      mass u v i * mass u v (t-r-i) := by
  let F := PowerSeries.mk (mass u v)
  let K := PowerSeries.mk (fun i => if i = 0 then 0 else v * u i)
  have he : F = 1 + K * F := series_eq u v
  have hd := congrArg PowerSeries.derivative he
  rw [map_add, derivative_one, zero_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have eq : PowerSeries.derivative F = PowerSeries.derivative K * (F * F) := by
    linear_combination F * hd - PowerSeries.derivative F * he
  cases t with
  | zero => simp
  | succ n =>
    have h := congrArg (coeff n) eq
    rw [coeff_derivative, coeffProduct] at h
    rw [shiftSum, mul_sum, mul_comm, Nat.cast_succ]
    simp only [F, coeff_mk] at h
    refine h.trans ?_
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_derivative, coeffProduct, Nat.succ_sub_succ_eq_sub]
    simp only [K, coeff_mk, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    ring

end
end DirectedPolymer.Internal.RenewalMoments
