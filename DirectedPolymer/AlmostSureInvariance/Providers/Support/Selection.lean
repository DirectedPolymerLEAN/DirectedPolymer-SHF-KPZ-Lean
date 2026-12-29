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
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultB1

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

lemma bySummableSelection (u a : ℕ → ℝ≥0∞) (b : ℕ → ℕ → ℝ≥0∞)
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ m, Tendsto (b m) atTop (𝓝 0))
    (h : ∀ m n : ℕ → ℕ, (∑' k, a (m k)) < ∞ → (∑' k, b (m k) (n k)) < ∞ →
      Tendsto (fun k => u (n k)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra bad
  have hf : ∃ᶠ n in atTop, ε < u n := by simpa only [Filter.Frequently,not_lt] using bad
  let r : ℝ≥0∞ := 1 / 2
  have hr : 0 < r := by unfold r; norm_num
  have hlt : r < 1 := by unfold r; norm_num
  have hs : (∑' k : ℕ, r^k) < ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)
  have ex (k : ℕ) : ∃ i j, a i ≤ r^k ∧ b i j ≤ r^k ∧ ε < u j := by
    obtain ⟨i,hi⟩ := (ha.eventually (gt_mem_nhds (show 0 < r^k from pos_iff_ne_zero.mpr (pow_ne_zero k hr.ne')))).exists
    obtain ⟨j,hj,ht⟩ := (hf.and_eventually ((hb i).eventually (gt_mem_nhds (show 0 < r^k from pos_iff_ne_zero.mpr (pow_ne_zero k hr.ne'))))).exists
    exact ⟨i,j,hi.le,ht.le,hj⟩
  choose m n h1 h2 h3 using ex
  have ht := h m n ((ENNReal.tsum_le_tsum h1).trans_lt hs) ((ENNReal.tsum_le_tsum h2).trans_lt hs)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact (h3 k).not_ge hk.le

lemma replacementMean {d : ℕ+} (R : Measure (ℕ → LatticeSite d)) [IsProbabilityMeasure R]
    (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hf : ∀ n, Measurable (F n))
    (hb : ∃ C, ∀ n b, |F n b| ≤ C) (m : ℕ)
    (hr : Tendsto (fun n => ∫ z, |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal
      |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let T := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
    fun i => if i < m then z.2 i else z.1 i
  have ht : Measurable T := Measurable.of_eval fun i => by
    by_cases h : i < m <;> simp only [T,h, ↓reduceIte] <;> fun_prop
  have hh := (ENNReal.continuous_ofReal.tendsto _).comp hr
  rw [ENNReal.ofReal_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have hi : Integrable (fun z => |F n z.1 - F n (T z)|) (R.prod R) := by
    refine Integrable.of_bound ?_ (C+C) (ae_of_all _ fun z => ?_)
    · simp only [← Real.norm_eq_abs]
      exact (((hf n).comp measurable_fst).sub ((hf n).comp ht)).norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (hC _ _) (hC _ _))
  exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
