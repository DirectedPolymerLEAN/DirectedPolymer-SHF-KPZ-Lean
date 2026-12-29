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
public import DirectedPolymer.GaussianCovariance.Critical2DKPZ.Gaussian.Harris
public import Mathlib.Probability.Martingale.Convergence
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
@[expose] noncomputable def keepSites (s : Finset ι) (x : ι → ℝ) := s.piecewise x (fun _ => 0)

lemma measurable_keepSites (s : Finset ι) : Measurable (keepSites s) :=
  (measurable_finsetPiecewise s).comp (measurable_id.prodMk measurable_const)

lemma keepSites_twice {s t : Finset ι} (h : s ⊆ t) (x : ι → ℝ) (y : ι → ℝ) :
    keepSites s (t.piecewise x y) = keepSites s x := by
  ext i
  by_cases hi : i ∈ s
  · simp [keepSites, Finset.piecewise, hi, h hi]
  · simp [keepSites, Finset.piecewise, hi]

@[expose, instance_reducible] noncomputable def firstSites (s : Finset ι) : MeasurableSpace (ι → ℝ) :=
  MeasurableSpace.comap (keepSites s) inferInstance

lemma firstSites_le (s : Finset ι) : firstSites s ≤ (inferInstance : MeasurableSpace (ι → ℝ)) :=
  measurable_iff_comap_le.mp (measurable_keepSites s)

lemma firstSites_mono : Monotone (firstSites (ι := ι)) := by
  intro s t h
  have ht : Measurable[firstSites t] (keepSites t) := measurable_iff_comap_le.mpr le_rfl
  refine measurable_iff_comap_le.mp ?_
  have e : keepSites s ∘ keepSites t = keepSites s := funext fun x => keepSites_twice h x _
  exact e ▸ ((measurable_keepSites s).comp ht)

lemma average_eq_condExp (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {f : (ι → ℝ) → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) :
    let P := Measure.infinitePi μ
    (fun x => ∫ y, f (s.piecewise x y) ∂P) =ᵐ[P] P[f | firstSites s] := by
  let P := Measure.infinitePi μ
  let g := fun x => ∫ y, f (s.piecewise x y) ∂P
  have hfi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have mg : Measurable g := measurable_integral_piecewise μ hm
  have hgi : Integrable g P := Integrable.of_bound mg.aestronglyMeasurable C
    (ae_of_all _ (norm_integral_piecewise_le μ hb))
  refine ae_eq_condExp_of_forall_setIntegral_eq (firstSites_le s) hfi
    (fun _ _ _ => hgi.integrableOn) ?_ ?_
  · intro A hA _
    have ma := firstSites_le s _ hA
    rw [← integral_indicator ma, ← integral_indicator ma]
    have ht := integral_integral_piecewise μ (s := s) (hfi.indicator ma)
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    obtain ⟨B, _, rfl⟩ := hA
    have hh (y : ι → ℝ) := keepSites_twice (s := s) (t := s) (fun _ h => h) x y
    by_cases hx : keepSites s x ∈ B <;>
      simp [Set.indicator, Set.mem_preimage, hh, hx]
  · have hs : Measurable[firstSites s] (keepSites s) := measurable_iff_comap_le.mpr le_rfl
    have ee : g ∘ keepSites s = g := by
      funext x
      apply dependsOn_integral_piecewise μ f
      intro i hi
      exact s.piecewise_eq_of_mem _ _ hi
    exact (show Measurable[firstSites s] g from ee ▸ mg.comp hs).aestronglyMeasurable

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
