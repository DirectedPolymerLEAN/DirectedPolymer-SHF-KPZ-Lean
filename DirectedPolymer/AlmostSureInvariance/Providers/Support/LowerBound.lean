module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.Cross

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs
open DirectedPolymer.Internal.InfiniteVolume.Proofs
noncomputable section
variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun y : ℝ => Real.exp (β*y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hw : WeakDisorder p ν β e P ω x)


include hi hl hw in
lemma lowerBound :
    let w := fun η j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
    ∀ᵐ η ∂P, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
      c ≤ weightedPathExpectation p (w η) x N (fun _ => 1) := by
  intro w
  filter_upwards [A4 p ν β e P ω hi hl x, hw] with η h hw'
  obtain ⟨l,hl',ht⟩ := hw'
  let Y := fun N => weightedPathExpectation p (w η) x N (fun _ => 1)
  have t : Tendsto Y atTop (𝓝 l) := by
    have ht' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
    rw [ENNReal.toReal_ofReal hl'.le] at ht'
    apply ht'.congr'
    filter_upwards with N
    simp only [Function.comp_apply,← (h N).2.1, ENNReal.toReal_ofReal (h N).1.le]
    rfl
  obtain ⟨k,hk⟩ := eventually_atTop.1 (t.eventually (lt_mem_nhds (half_lt_self hl')))
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.range (k+1)) Y
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos k)⟩
  refine ⟨min (l/2) (Y i),lt_min (half_pos hl') (h i).1, fun N => ?_⟩
  rcases le_total k N with hN|hN
  · exact (min_le_left _ _).trans (hk N hN).le
  · exact (min_le_right _ _).trans (hmin N (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))

lemma summableCrossings {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℕ → ℝ) (a b : ℕ → ℝ≥0∞)
    (ha : ∑' n, a n < ∞) (hb : ∑' n, b n < ∞)
    (h : ∀ u : ℝ, 0 < u → ∀ n, ENNReal.ofReal u * P {η | ∃ N, u ≤ |X n η N|} ≤ a n + b n) :
    ∀ᵐ η ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ N, |X n η N| < ε := by
  let u := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hc : ∀ᵐ η ∂P, ∀ j, ∀ᶠ n in atTop, η ∉ {z | ∃ N, u j ≤ |X n z N|} := by
    refine ae_all_iff.mpr fun j => ae_eventually_notMem ?_
    have hu : 0 < u j := by unfold u; positivity
    have hh := ENNReal.tsum_le_tsum (h (u j) hu)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add] at hh
    intro e
    exact (hh.trans_lt (ENNReal.add_lt_top.mpr ⟨ha,hb⟩)).ne
      (ENNReal.mul_eq_top.mpr (.inl ⟨(ENNReal.ofReal_pos.mpr hu).ne',e⟩))
  filter_upwards [hc] with η hη
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hη j] with n hn
  exact fun N => lt_trans (lt_of_not_ge (fun t => hn ⟨N,t⟩)) hj

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
