module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsComparison
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open PredictiveOverlapAndSecondMoments

/-- A finite subsum gives a lower bound for the second moment. The limit
uses positivity of the original summands, before centering. -/
theorem varianceLower {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (π : ι → ℝ)
    (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1) (Y : ι → Ω → ℝ)
    (hi : iIndepFun Y P) (hy : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
    (h2 : ∀ i, MemLp (Y i) 2 P) (he : ∀ i, (∫ η, Y i η ∂P) = 1)
    (v : ℝ) (hv : ∀ i, variance (Y i) P = v)
    (hZ : Integrable (fun η => (∑' i, π i * Y i η)^2) P) :
    v * (∑' i, π i^2) + 1 ≤ ∫ η, (∑' i, π i * Y i η)^2 ∂P := by
  have hs' := (OverlapAndLayerRemoval.Proofs.weights_mean_one hp hs hy
    (fun i => (h2 i).integrable (by norm_num)) he).1
  let F := fun i η => π i * Y i η
  have hF (i) : MemLp (F i) 2 P := (h2 i).const_mul _
  have hiF : iIndepFun F P := hi.comp (fun i r => π i * r) (fun i => measurable_const.mul measurable_id)
  have htπ : Tendsto (fun s : Finset ι => ∑ i ∈ s, π i) atTop (𝓝 1) := hs
  have hts : Tendsto (fun s : Finset ι => ∑ i ∈ s, π i ^ 2) atTop (𝓝 (∑' i, π i ^ 2)) :=
    (weight_sq hp hs).hasSum
  have ht := (hts.const_mul v).add (htπ.pow 2)
  rw [one_pow] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun s => ?_)
  have hi' := memLp_finsetSum' s (fun i _ => hF i)
  have hh := IndepFun.variance_sum (s := s) (X := F) (fun i _ => hF i)
    (fun i _ j _ h => hiF.indepFun h)
  rw [variance_eq_sub hi'] at hh
  have hm : (∫ η, (∑ i ∈ s, F i) η ∂P) = ∑ i ∈ s, π i := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hF i).integrable (by norm_num))]
    simp only [F, integral_const_mul, he, mul_one]
  rw [hm] at hh
  simp only [F, variance_const_mul, hv, ← Finset.sum_mul, Pi.pow_apply] at hh
  have hle : (∫ η, ((∑ i ∈ s, F i) η)^2 ∂P) ≤ ∫ η, (∑' i, π i * Y i η)^2 ∂P := by
    refine integral_mono_ae hi'.integrable_sq hZ ?_
    filter_upwards [hs',ae_all_iff.mpr hy] with η hη hpos
    simp only [Finset.sum_apply, F]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hpos i).le)
      (hη.1.sum_le_tsum s fun i _ => mul_nonneg (hp i) (hpos i).le) 2
  apply le_trans _ hle
  dsimp only [F]
  linarith only [hh]

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
