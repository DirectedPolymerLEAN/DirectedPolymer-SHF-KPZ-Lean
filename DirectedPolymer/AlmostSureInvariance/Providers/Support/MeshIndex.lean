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

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

lemma meshIndex (a : ℕ) (ha : 0 < a) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ (∀ n, n ≤ (j n + 1)^a) ∧
      Tendsto (fun n : ℕ => (n : ℝ) / ↑((j n + 1)^a)) atTop (𝓝 1) := by
  have h (n : ℕ) : ∃ i : ℕ, n ≤ (i+1)^a :=
    ⟨n,(Nat.le_succ n).trans (Nat.le_self_pow ha.ne' _)⟩
  let j := fun n => Nat.find (h n)
  have hu (n) : n ≤ (j n + 1)^a := Nat.find_spec (h n)
  have hl (n) : (j n)^a ≤ n := by
    have hp : j n = 0 ∨ 0 < j n := Nat.eq_zero_or_pos _
    rcases hp with hz | hp
    · rw [hz,zero_pow ha.ne']; exact Nat.zero_le _
    have hi : ¬ n ≤ ((j n - 1)+1)^a :=
      Nat.find_min (h n) (show j n - 1 < j n by omega)
    rw [Nat.sub_add_cancel hp] at hi
    exact (lt_of_not_ge hi).le
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_gt_atTop ((b+1)^a)] with n hn
    by_contra! hh
    exact hn.not_ge ((hu n).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hh.le) _))
  refine ⟨j,hj,hu,?_⟩
  have ht := ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow a).comp hj
  rw [one_pow] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    simp only [Function.comp_apply, div_pow, Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl n) (by positivity)
  · intro n
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hu n)

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
