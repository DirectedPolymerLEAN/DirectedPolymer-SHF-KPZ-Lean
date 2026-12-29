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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.Oscillation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

variable {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {α : Type u} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
lemma test_integrable (f : E →ᵇ ℝ) {X : α → E} (hx : Measurable X) :
    Integrable (fun a => f (X a)) P :=
  Integrable.of_bound (f.continuous.measurable.comp hx).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)

lemma small_displacement (μ : Measure E) [IsProbabilityMeasure μ]
    (X Y : ℕ → α → E) (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hl : ∀ g : E →ᵇ ℝ, Tendsto (fun n => ∫ a, g (X n a) ∂P) atTop (𝓝 (∫ y, g y ∂μ)))
    (hd : TendstoInMeasure P (fun n a => dist (X n a) (Y n a)) atTop (fun _ => 0))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ a, |f (X n a) - f (Y n a)| ∂P) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g,k,hg,hn,h⟩ := oscillation_bound μ f (ε/4) (by positivity)
  let r := ε/4 / (k+1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hk : (k : ℝ) * r ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hμ := (tendstoInMeasure_iff_measureReal_norm.mp hd r hr).mul_const (2*‖f‖)
  simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,zero_mul] at hμ
  filter_upwards [(hl g).eventually (gt_mem_nhds (hg.trans (by linarith : ε/4 < ε/2))),
    hμ.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n ham hbm
  obtain ⟨S,hs,hm,he⟩ := exists_measurable_superset P {a | r ≤ dist (X n a) (Y n a)}
  have iS : Integrable (S.indicator (fun _ => 2*‖f‖)) P := (integrable_const _).indicator hm
  have ig : Integrable (fun a => g (X n a)) P := test_integrable g (hx n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h0 : (∫ a, |f (X n a) - f (Y n a)| ∂P) ≤ ∫ a, g (X n a) + (ε/4) +
      S.indicator (fun _ => 2*‖f‖) a ∂P := by
    refine integral_mono ((test_integrable f (hx n)).sub (test_integrable f (hy n))).abs
      ((ig.add (integrable_const _)).add iS) ?_
    intro a
    dsimp only [Pi.add_apply,Pi.sub_apply]
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha,← Real.dist_eq]
      exact (f.dist_le_two_norm _ _).trans (le_add_of_nonneg_left (add_nonneg (hn _) (by positivity)))
    rw [Set.indicator_of_notMem ha,add_zero]
    have ht : dist (X n a) (Y n a) < r := lt_of_not_ge (fun hh => ha (hs hh))
    exact (h _ _).trans (add_le_add_right ((mul_le_mul_of_nonneg_left ht.le
      (Nat.cast_nonneg k)).trans hk) _)
  erw [integral_add (ig.add (integrable_const _)) iS, integral_add ig (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hm,smul_eq_mul,Measure.real,he] at h0
  exact h0.trans_lt ((add_lt_add (add_lt_add_left ham (ε/4)) hbm).trans_eq (by ring))

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
