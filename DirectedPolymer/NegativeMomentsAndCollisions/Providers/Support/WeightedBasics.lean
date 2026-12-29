module
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Mixture
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSqrt
public import DirectedPolymer.PolymerComparisons.Providers.Support.RatioJensen
public import DirectedPolymer.NegativeMoments.Providers.Support.InverseConvex
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

open PredictiveOverlapAndSecondMoments

lemma average_sum {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : HasSum a 1)
    (Y : ι → Ω → ℝ) (hp : ∀ᵐ z ∂P, ∀ i, 0 < Y i z)
    (hi : ∀ i, Integrable (Y i) P) (b : ℝ) (he : ∀ i, (∫ z, Y i z ∂P) = b) :
    let S := fun z => ∑' i, a i * Y i z
    (∀ᵐ z ∂P, HasSum (fun i => a i * Y i z) (S z) ∧ 0 < S z) ∧
    Integrable S P ∧ (∫ z, S z ∂P) = b := by
  intro S
  have h : HasSum (fun i => ∫ z, a i * Y i z ∂P) b := by
    simpa only [integral_const_mul, he,one_mul] using hs.mul_right b
  obtain ⟨ht,hm,heq⟩ := mixture_sum (P := P) (F := fun i z => a i * Y i z)
    (fun i => hp.mono fun z hz => mul_nonneg (ha i) (hz i).le)
    (fun i => (hi i).const_mul _) h.summable
  refine ⟨?_,hm,heq.unique h⟩
  have hex : ∃ i, 0 < a i := by
    by_contra! h0
    have hzero : a = fun _ => 0 := funext fun i => le_antisymm (h0 i) (ha i)
    rw [hzero] at hs
    simpa using hs.tsum_eq
  obtain ⟨i,hpos⟩ := hex
  filter_upwards [ht,hp] with z hz hY
  exact ⟨hz.hasSum, hz.tsum_pos (fun j => mul_nonneg (ha j) (hY j).le) i (mul_pos hpos (hY i))⟩

lemma sqrt_square_int {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hi : Integrable S P)
    (hp : ∀ᵐ z ∂P, 0 < S z) :
    Integrable (fun z => (Real.sqrt (S z) - 1)^2) P ∧
    (∫ z, (Real.sqrt (S z) - 1)^2 ∂P) =
      (∫ z, S z ∂P) - 2 * (∫ z, Real.sqrt (S z) ∂P) + 1 := by
  have hu := (EndpointOverlapAndWeakDisorder.integrable_root hi).const_mul (2 : ℝ)
  have he : (fun z => (Real.sqrt (S z) - 1)^2) =ᵐ[P]
      fun z => S z - 2 * Real.sqrt (S z) + 1 := by
    filter_upwards [hp] with z hz
    nlinarith [Real.sq_sqrt hz.le]
  refine ⟨((hi.sub hu).add (integrable_const _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (show Integrable (fun z => S z - 2 * Real.sqrt (S z)) P from hi.sub hu) (integrable_const _),
    integral_sub hi hu, integral_const_mul]
  simp

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
