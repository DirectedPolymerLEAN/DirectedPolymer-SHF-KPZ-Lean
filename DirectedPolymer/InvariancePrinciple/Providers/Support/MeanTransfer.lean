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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.SmallDisplacement
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

lemma from_mean {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (c : ℝ) (hi : ∀ n, Integrable (Y n) P)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (∫ η, |Y n η - c| ∂P) < ε) :
    Tendsto (fun n => ∫ η, |Y n η - c| ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P Y atTop (fun _ => c) := by
  have h : Tendsto (fun n => ∫ η, |Y n η - c| ∂P) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ht ε he] with n hn
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine ⟨h,tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_⟩
  have t := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rw [ENNReal.ofReal_zero] at t
  apply t.congr'
  refine Eventually.of_forall fun n => ?_
  have hD : Integrable (Y n - fun _ => c) P := (hi n).sub (integrable_const c)
  dsimp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_enorm hD.aestronglyMeasurable]
  exact (ofReal_integral_eq_lintegral_ofReal hD.abs (ae_of_all _ fun _ => abs_nonneg _)).trans
    (lintegral_congr fun _ => (Real.enorm_eq_ofReal_abs _).symm)

lemma replacement_for_test {d : ℕ+} (p : PMF (LatticeSite d))
    {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (X : ℕ → (ℕ → LatticeSite d) → E)
    (hx : ∀ n, Measurable (X n)) (f : E →ᵇ ℝ) (m : ℕ)
    (hl : ∀ g : E →ᵇ ℝ, Tendsto (fun n => ∫ b, g (X n b) ∂referenceWalkIncrementLaw p)
      atTop (𝓝 (∫ y, g y ∂μ)))
    (hd : TendstoInMeasure ((referenceWalkIncrementLaw p).prod (referenceWalkIncrementLaw p))
      (fun n z => dist (X n z.1) (X n (fun i => if i < m then z.2 i else z.1 i))) atTop (fun _ => 0)) :
    let R := referenceWalkIncrementLaw p
    Tendsto (fun n => ∫ z, |f (X n z.1) - f (X n (fun i => if i < m then z.2 i else z.1 i))|
      ∂(R.prod R)) atTop (𝓝 0) := by
  intro R
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  refine small_displacement (P := R.prod R) μ (fun n z => X n z.1)
    (fun n z => X n (fun i => if i < m then z.2 i else z.1 i))
    (fun n => (hx n).comp measurable_fst) ?_ ?_ hd f
  · intro n
    apply (hx n).comp
    refine Measurable.of_eval fun i => ?_
    by_cases h : i < m <;> simp [h] <;> fun_prop
  intro g
  refine (hl g).congr' (Eventually.of_forall fun n => ?_)
  have hi : Integrable (fun b => g (X n b)) R := test_integrable g (hx n)
  dsimp only
  rw [integral_prod _ (hi.comp_fst R)]
  simp only [integral_const,probReal_univ,one_smul]; rfl

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
