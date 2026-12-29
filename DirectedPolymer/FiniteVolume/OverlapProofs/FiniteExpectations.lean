module

public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
public section

theorem finite_indicator_expectation {α β κ : Type*} [Fintype κ] [DecidableEq β]
    (q : PMF α) (g : κ → α → β) (s : α) (D : ℝ) :
    Summable (fun t => (q t).toReal *
      ((∑ k, if g k s = g k t then (1 : ℝ) else 0) / D)) ∧
    (∑' t, (q t).toReal *
      ((∑ k, if g k s = g k t then (1 : ℝ) else 0) / D)) =
      (∑ k, ((q.map (g k)) (g k s)).toReal) / D := by
  have hs (k : κ) : Summable (fun t => (q t).toReal *
      (if g k s = g k t then (1 : ℝ) else 0)) :=
    bounded_expectation_summable q _ (fun t => by split_ifs <;> norm_num)
  have hsum : Summable (fun t => ∑ k, (q t).toReal *
      (if g k s = g k t then (1 : ℝ) else 0)) :=
    (hasSum_sum (fun k _ => (hs k).hasSum)).summable
  constructor
  · simpa only [← mul_div_assoc, Finset.mul_sum] using hsum.div_const D
  · simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [tsum_div_const, Summable.tsum_finsetSum (fun k _ => hs k)]
    simp_rw [map_real_indicator]

theorem finite_visit_expectation {α β κ : Type*} [Fintype κ]
    (q : PMF α) (g : κ → α → β) (D : ℝ) :
    Summable (fun s => (q s).toReal *
      ((∑ k, ((q.map (g k)) (g k s)).toReal) / D)) ∧
    (∑' s, (q s).toReal *
      ((∑ k, ((q.map (g k)) (g k s)).toReal) / D)) =
      (∑ k, ∑' y, (((q.map (g k)) y).toReal) ^ 2) / D := by
  classical
  have hs (k : κ) : Summable (fun s => (q s).toReal *
      ((q.map (g k)) (g k s)).toReal) :=
    bounded_expectation_summable q _ (fun s => pmf_real_bounds _ _)
  have hsum : Summable (fun s => ∑ k, (q s).toReal *
      ((q.map (g k)) (g k s)).toReal) :=
    (hasSum_sum (fun k _ => (hs k).hasSum)).summable
  constructor
  · simpa only [← mul_div_assoc, Finset.mul_sum] using hsum.div_const D
  · simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [tsum_div_const, Summable.tsum_finsetSum (fun k _ => hs k)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simpa only [pow_two] using map_real_expectation q (g k)
      (fun y => ((q.map (g k)) y).toReal) (fun _ => ENNReal.toReal_nonneg)

end
end DirectedPolymer.Internal.GibbsOverlap
