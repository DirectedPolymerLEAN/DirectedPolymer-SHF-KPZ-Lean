module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Proofs
public section

variable {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ ξ' : ι → Ω → ℝ}
  {ψ φ : Finset ι → ℝ} {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem nonneg_count {α : Type*} [Countable α] {W : α → Ω → ℝ}
    (hw : ∀ a, Integrable (W a) P) (hp : ∀ a, ∀ᵐ η ∂P, 0 ≤ W a η)
    (hs : Summable (fun a => ∫ η, W a η ∂P)) :
    (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
    Integrable (fun η => ∑' a, W a η) P ∧
    HasSum (fun a => ∫ η, W a η ∂P) (∫ η, ∑' a, W a η ∂P) := by
  let g := fun a η => ENNReal.ofReal (W a η)
  have hg : ∀ a, AEMeasurable (g a) P := fun a => (hw a).aemeasurable.ennreal_ofReal
  have hm : AEMeasurable (fun η => ∑' a, g a η) P := AEMeasurable.tsum hg
  have ht : (∫⁻ η, ∑' a, g a η ∂P) ≠ ∞ := by
    rw [lintegral_tsum hg]
    simp only [g, ← ofReal_integral_eq_lintegral_ofReal (hw _) (hp _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => integral_nonneg_of_ae (hp a)) hs]
    exact ENNReal.ofReal_ne_top
  have he : ∀ᵐ η ∂P, ∀ a, (g a η).toReal = W a η := by
    filter_upwards [ae_all_iff.mpr hp] with η hη a
    exact ENNReal.toReal_ofReal (hη a)
  refine ⟨?_, (integrable_toReal_of_lintegral_ne_top hm ht).congr ?_, ?_⟩
  · filter_upwards [ae_lt_top' hm ht,he] with η hη h
    exact (ENNReal.summable_toReal hη.ne).congr h
  · filter_upwards [he] with η h
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr h
  · refine hasSum_integral_of_summable_integral_norm hw (hs.congr fun a => ?_)
    apply integral_congr_ae
    filter_upwards [hp a] with η hη
    exact (Real.norm_of_nonneg hη).symm

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
