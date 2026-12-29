module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultC2
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

variable {d : ℕ+} (c : Fin (d : ℕ) → ℝ) (scale : ℕ → ℝ)
lemma determined (n : ℕ) (b b' : ℕ → LatticeSite d) (h : ∀ i, i < n → b i = b' i) :
    rescaledWalkPath c scale n b = rescaledWalkPath c scale n b' := by
  ext t j
  simp only [rescaledWalkPath, ContinuousMap.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma path_measurable (n : ℕ) : Measurable (rescaledWalkPath c scale n) := by
  let F := fun a : PathIncrements d (n-0) => rescaledWalkPath c scale n (fill n a)
  let X := fun (b : ℕ → LatticeSite d) (i : Fin (n-0)) => b i.val
  have hm : Measurable X := Measurable.of_eval fun i => measurable_pi_apply i.val
  have he : rescaledWalkPath c scale n = F ∘ X := by
    ext1 b
    apply determined
    intro i hi
    simp [fill,hi,X]
  rw [he]
  exact (measurable_of_countable F).comp hm

lemma path_difference (h : Tendsto scale atTop atTop)
    (m : ℕ) (b b' : ℕ → LatticeSite d) (he : ∀ i, m ≤ i → b i = b' i) :
    Tendsto (fun n => dist (rescaledWalkPath c scale n b) (rescaledWalkPath c scale n b')) atTop (𝓝 0) := by
  let g := fun k => dist (fun i => (b k i : ℝ)) (fun i => (b' k i : ℝ))
  let B := ∑ k ∈ Finset.range m, g k
  have hn : 0 ≤ B := Finset.sum_nonneg fun _ _ => dist_nonneg
  have ht : Tendsto (fun n => B / scale n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0), eventually_ge_atTop m] with n hpos hmn
  have h0 := div_nonneg hn hpos.le
  apply (ContinuousMap.dist_le h0).mpr
  intro t
  apply (dist_pi_le_iff h0).mpr
  intro i
  let a := fun k : ℕ => min 1 (max 0 (t.val * (n : ℝ) - (k : ℝ)))
  simp only [rescaledWalkPath, ContinuousMap.coe_mk,Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos hpos,← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hpos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have eq : B = ∑ k ∈ Finset.range n, g k := by
    refine Finset.sum_subset (Finset.range_mono hmn) fun k _ hk => ?_
    simp [g, he k (le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))]
  rw [eq]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : 0 ≤ a k := le_min zero_le_one (le_max_left _ _)
  have h1 : a k ≤ 1 := min_le_left _ _
  change |a k * ((b k i : ℝ) - c i) - a k * ((b' k i : ℝ) - c i)| ≤ g k
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hk]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
    (by rw [← Real.dist_eq]; exact dist_le_pi_dist (fun i => (b k i : ℝ)) (fun i => (b' k i : ℝ)) i)

lemma path_replacement (p : PMF (LatticeSite d)) (h : Tendsto scale atTop atTop) (m : ℕ) :
    let R := referenceWalkIncrementLaw p
    TendstoInMeasure (R.prod R) (fun n z => dist (rescaledWalkPath c scale n z.1)
      (rescaledWalkPath c scale n (fun i => if i < m then z.2 i else z.1 i))) atTop (fun _ => 0) := by
  intro R
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  refine tendstoInMeasure_of_tendsto_ae ?_ (ae_of_all _ fun z => path_difference c scale h m _ _
    (fun i hi => (ite_eq_right (not_lt.mpr hi)).symm))
  intro n
  apply Measurable.aestronglyMeasurable
  apply ((path_measurable c scale n).comp measurable_fst).dist
  apply (path_measurable c scale n).comp
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < m <;> simp [hi] <;> fun_prop

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
