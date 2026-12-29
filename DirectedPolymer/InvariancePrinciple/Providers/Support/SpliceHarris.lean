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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA1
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
variable {ι : Type u} [Countable ι] [DecidableEq ι]

lemma integrable_event {α : Type u} [MeasurableSpace α] {Q : Measure α}
    {U E : α → ℝ} (hU : Integrable U Q) (hE : Measurable E)
    (hb : ∀ x, E x ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun x => U x * E x) Q := by
  refine hU.norm.mono' (hU.aestronglyMeasurable.mul hE.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2

lemma splice_harris (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) (U V E : (ι → ℝ) → ℝ)
    (hs : ∀ a b, U (s.piecewise a b) = U b)
    (ht : ∀ a b, V (s.piecewise a b) = V a)
    (hU : Measurable U) (hV : Measurable V) (hE : Measurable E)
    (h0 : ∀ a, 0 ≤ U a) (h1 : ∀ a, 0 ≤ V a) (hb : ∀ a, E a ∈ Set.Icc (0 : ℝ) 1)
    (hm : Monotone V) (he : ∀ b, Monotone (fun a => E (s.piecewise a b)))
    (hu : Integrable U (Measure.infinitePi μ)) (hv : Integrable V (Measure.infinitePi μ))
    (huv : Integrable (fun a => U a * V a) (Measure.infinitePi μ))
    (hme : (∫ a, V a ∂Measure.infinitePi μ) = 1) :
    (∫ a, U a * E a ∂Measure.infinitePi μ) ≤
      ∫ a, U a * V a * E a ∂Measure.infinitePi μ := by
  let Q := Measure.infinitePi μ
  let J := fun a => ∫ b, U b * E (s.piecewise a b) ∂Q
  have hJ : Measurable J := by
    exact ((hU.comp measurable_snd).mul
      (hE.comp (measurable_finsetPiecewise s))).stronglyMeasurable.integral_prod_right'.measurable
  have iJ (a) : Integrable (fun b => U b * E (s.piecewise a b)) Q :=
    integrable_event hu (hE.comp (measurable_finsetPiecewise_right s a)) (fun _ => hb _)
  have nJ (a) : 0 ≤ J a := integral_nonneg fun b => mul_nonneg (h0 b) (hb _).1
  have bJ (a) : J a ≤ ∫ b, U b ∂Q := integral_mono (iJ a) hu
    (fun b => mul_le_of_le_one_right (h0 b) (hb _).2)
  have mJ : Monotone J := fun a b h => integral_mono (iJ a) (iJ b)
    (fun c => mul_le_mul_of_nonneg_left (he c h) (h0 c))
  have i1 : Integrable J Q := Integrable.of_bound hJ.aestronglyMeasurable _
    (ae_of_all _ (fun a => (Real.norm_of_nonneg (nJ a)).le.trans (bJ a)))
  have i2 : Integrable (fun a => V a * J a) Q := by
    refine (hv.mul_const (∫ b, U b ∂Q)).mono' (hV.mul hJ).aestronglyMeasurable ?_
    refine ae_of_all _ fun a => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (h1 a) (nJ a))]
    exact mul_le_mul_of_nonneg_left (bJ a) (h1 a)
  have h := A1 μ V J hV hJ hm mJ h1 nJ hv i1 i2
  rw [hme, one_mul] at h
  rw [← integral_integral_piecewise μ (s := s) (integrable_event hu hE hb),
      ← integral_integral_piecewise μ (s := s) (integrable_event huv hE hb)]
  simp only [hs, ht]
  refine h.trans_eq ?_
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  simp only [J, Q, ← integral_const_mul, mul_left_comm (V a), mul_assoc]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
