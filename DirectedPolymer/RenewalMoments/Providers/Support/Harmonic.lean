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
public import Mathlib.NumberTheory.ZetaValues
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

theorem reflectGap (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f (n+1-i) = ∑ i ∈ Icc 1 n, f i := by
  apply sum_nbij' (fun i => n+1-i) (fun i => n+1-i)
  all_goals simp only [mem_Icc]; intros; first | trivial | omega

theorem crossingHarmonic (t : ℕ) :
    (∑ r ∈ Icc 1 t, (1 / (r : ℝ)) * ∑ k ∈ Icc (t-r+1) t, 1 / (k : ℝ)) =
      ∑ r ∈ Icc 1 t, 1 / (r : ℝ)^2 := by
  let g := fun k : ℕ => 1 / (k : ℝ)
  induction t with
  | zero => simp
  | succ n ih =>
    let a := g (n+1)
    let H := ∑ i ∈ Icc 1 n, g i
    have hsub (r : ℕ) (hr : r ∈ Icc 1 n) :
        g r * (∑ k ∈ Icc (n+1-r+1) (n+1), g k) =
        g r * (∑ k ∈ Icc (n-r+1) n, g k) +
        g r * a - g r * g (n+1-r) := by
      have := mem_Icc.mp hr
      rw [sum_Icc_succ_top (by omega), show n-r+1 = n+1-r by omega]
      have he : Icc (n+1-r) n = insert (n+1-r) (Icc (n+1-r+1) n) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      rw [he, sum_insert (by simp)]
      unfold a
      ring
    have hsum : (∑ r ∈ Icc 1 n, g r * g (n+1-r)) = (H+H)*a := by
      calc
        _ = ∑ r ∈ Icc 1 n, (g r + g (n+1-r))*a := by
          apply sum_congr rfl
          intro r hr
          have := mem_Icc.mp hr
          have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hnr : 0 < (n : ℝ) + 1 - r := by
            have := Nat.cast_le (α := ℝ) |>.mpr this.2
            linarith
          unfold a g
          rw [Nat.cast_sub (by omega : r ≤ n+1), Nat.cast_add, Nat.cast_one]
          field_simp
          ring
        _ = _ := by rw [← sum_mul, sum_add_distrib, reflectGap]
    change (∑ r ∈ Icc 1 (n+1), g r * ∑ k ∈ Icc (n+1-r+1) (n+1), g k) = _
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (f := fun r : ℕ => 1 / (r : ℝ)^2) (by omega),
        sum_congr rfl hsub, sum_sub_distrib, sum_add_distrib, hsum, ← sum_mul,
        Nat.sub_self, zero_add, sum_Icc_succ_top (by omega), ← ih]
    change _ + H * a - (H+H)*a + a*(H+a) = _ + _
    rw [show 1 / ((n+1 : ℕ) : ℝ)^2 = a^2 by unfold a g; ring]
    unfold H a g
    ring

end
end DirectedPolymer.Internal.RenewalMoments
