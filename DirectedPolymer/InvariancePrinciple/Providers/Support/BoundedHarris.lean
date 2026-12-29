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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ConditionalAverage
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

open Critical2DKPZ.Gaussian
variable {ι : Type u} [DecidableEq ι]
lemma average_limit (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : ℕ → Finset ι) (hmono : Monotone s) (hs : Tendsto s atTop atTop)
    {f : (ι → ℝ) → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    let P := Measure.infinitePi μ
    ∀ᵐ x ∂P, Tendsto (fun n => ∫ y, f ((s n).piecewise x y) ∂P) atTop (𝓝 (f x)) := by
  let P := Measure.infinitePi μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ι → ℝ)) :=
    ⟨fun n => firstSites (s n), firstSites_mono.comp hmono, fun _ => firstSites_le _⟩
  have hsigma : (⨆ n, ℱ n) = (inferInstance : MeasurableSpace (ι → ℝ)) := by
    refine le_antisymm (iSup_le ℱ.le) ?_
    change (⨆ i : ι, MeasurableSpace.comap (fun b : ι → ℝ => b i) inferInstance) ≤ _
    refine iSup_le fun i => ?_
    obtain ⟨n,hn⟩ := (hs.eventually (eventually_ge_atTop ({i} : Finset ι))).exists
    have hi : i ∈ s n := hn (Finset.mem_singleton_self _)
    refine le_trans ?_ (le_iSup ℱ n)
    have hk : Measurable[firstSites (s n)] (keepSites (s n)) := measurable_iff_comap_le.mpr le_rfl
    apply measurable_iff_comap_le.mp
    simpa only [Function.comp_def, keepSites, Finset.piecewise_eq_of_mem _ _ _ hi] using
      (measurable_pi_apply i).comp hk
  have hfi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have hc := hfi.tendsto_ae_condExp (ℱ := ℱ) (by rw [hsigma]; exact hm.stronglyMeasurable)
  filter_upwards [hc, ae_all_iff.mpr (fun n => average_eq_condExp μ (s n) hm hb)] with x hx h
  exact hx.congr (fun n => (h n).symm)

lemma harrisBounded [Countable ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f g : (ι → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfm : Monotone f) (hgm : Monotone g)
    {C : ℝ} (bf : ∀ y, ‖f y‖ ≤ C) (bg : ∀ y, ‖g y‖ ≤ C) :
    let P := Measure.infinitePi μ
    (∫ y, f y ∂P) * (∫ y, g y ∂P) ≤ ∫ y, f y * g y ∂P := by
  obtain ⟨s, hm, hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  let P := Measure.infinitePi μ
  let a := fun (h : (ι → ℝ) → ℝ) n x => ∫ y, h ((s n).piecewise x y) ∂P
  have hf' : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ bf)
  have hg' : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ bg)
  have ht : Tendsto (fun n => ∫ x, a f n x * a g n x ∂P) atTop
      (𝓝 (∫ x, f x * g x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C*C) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun x => ?_) ?_
    · exact ((measurable_integral_piecewise μ hf).mul
        (measurable_integral_piecewise μ hg)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (norm_integral_piecewise_le μ bf x) (norm_integral_piecewise_le μ bg x)
        (norm_nonneg _) ((norm_nonneg (f x)).trans (bf x))
    · filter_upwards [average_limit μ s hm hs hf bf, average_limit μ s hm hs hg bg] with x H K
      exact H.mul K
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have h := infinitePi_harris_dependsOn μ (s n) (C := C)
    (monotone_integral_piecewise μ hfm hf bf) (monotone_integral_piecewise μ hgm hg bg)
    (measurable_integral_piecewise μ hf) (measurable_integral_piecewise μ hg)
    (dependsOn_integral_piecewise μ f) (dependsOn_integral_piecewise μ g)
    (norm_integral_piecewise_le μ bf) (norm_integral_piecewise_le μ bg)
  rw [integral_integral_piecewise μ hf', integral_integral_piecewise μ hg'] at h
  exact h

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
