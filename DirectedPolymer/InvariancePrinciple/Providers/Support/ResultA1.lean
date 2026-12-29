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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.BoundedHarris
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem A1 : (
∀ {ι : Type u} [Countable ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (f g : (ι → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
  (hfm : Monotone f) (hgm : Monotone g)
  (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y),
  let P := Measure.infinitePi μ
  Integrable f P → Integrable g P → Integrable (fun y => f y * g y) P →
    (∫ y, f y ∂P) * (∫ y, g y ∂P) ≤ ∫ y, f y * g y ∂P
) := by
  intro ι _ μ _ f g hf hg hfm hgm hfn hgn P hfi hgi hp
  let a := fun (h : (ι → ℝ) → ℝ) (n : ℕ) x => min (h x) (n : ℝ)
  have am {h : (ι → ℝ) → ℝ} (hh : Measurable h) (n : ℕ) : Measurable (a h n) :=
    hh.min measurable_const
  have ab {h : (ι → ℝ) → ℝ} (hh : ∀ x, 0 ≤ h x) (n : ℕ) (x : ι → ℝ) :
      ‖a h n x‖ ≤ (n : ℝ) ∧ ‖a h n x‖ ≤ ‖h x‖ := by
    unfold a
    rw [Real.norm_of_nonneg (le_min (hh x) (by positivity)), Real.norm_of_nonneg (hh x)]
    exact ⟨min_le_right _ _, min_le_left _ _⟩
  have atd (h : (ι → ℝ) → ℝ) (x) : Tendsto (fun n => a h n x) atTop (𝓝 (h x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (h x))]
      with n hn using (min_eq_left hn).symm
  have it {h : (ι → ℝ) → ℝ} (hh : Measurable h) (hn : ∀ x, 0 ≤ h x) (hi : Integrable h P) :
      Tendsto (fun n => ∫ x, a h n x ∂P) atTop (𝓝 (∫ x, h x ∂P)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (am hh n).aestronglyMeasurable)
      hi.norm (fun n => ae_of_all _ fun x => (ab hn n x).2) (ae_of_all _ (atd h))
  have prod : Tendsto (fun n => ∫ x, a f n x * a g n x ∂P) atTop
      (𝓝 (∫ x, f x * g x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((am hf n).mul (am hg n)).aestronglyMeasurable) hp.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (atd f x).mul (atd g x))
    simp only [norm_mul]
    exact mul_le_mul (ab hfn n x).2 (ab hgn n x).2 (norm_nonneg _) (norm_nonneg _)
  refine le_of_tendsto_of_tendsto ((it hf hfn hfi).mul (it hg hgn hgi)) prod
    (Eventually.of_forall fun n => ?_)
  exact harrisBounded μ (a f n) (a g n) (am hf n) (am hg n)
    (fun _ _ h => min_le_min (hfm h) le_rfl) (fun _ _ h => min_le_min (hgm h) le_rfl)
    (fun x => (ab hfn n x).1) (fun x => (ab hgn n x).1)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
