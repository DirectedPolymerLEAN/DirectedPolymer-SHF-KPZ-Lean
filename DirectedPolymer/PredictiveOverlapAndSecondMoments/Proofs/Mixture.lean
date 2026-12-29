module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {π : ι → ℝ} {Y : ι → Ω → ℝ}

theorem weight_sq (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1) :
    Summable (fun i => π i ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hs.summable
  rw [sq]
  exact mul_le_of_le_one_right (hp i) ((hs.summable.le_tsum i (fun i _ => hp i)).trans_eq hs.tsum_eq)

omit [IsProbabilityMeasure P] in
theorem mixture_sum [Countable ι] {F : ι → Ω → ℝ}
    (hn : ∀ i, ∀ᵐ η ∂P, 0 ≤ F i η) (hi : ∀ i, Integrable (F i) P)
    (hs : Summable (fun i => ∫ η, F i η ∂P)) :
    (∀ᵐ η ∂P, Summable fun i => F i η) ∧ Integrable (fun η => ∑' i, F i η) P ∧
    HasSum (fun i => ∫ η, F i η ∂P) (∫ η, ∑' i, F i η ∂P) := by
  have hm (i) := (hi i).aemeasurable.ennreal_ofReal
  have he : (∫⁻ η, ∑' i, ENNReal.ofReal (F i η) ∂P) < ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← fun i => ofReal_integral_eq_lintegral_ofReal (hi i) (hn i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg_of_ae (hn i)) hs]
    exact ENNReal.ofReal_lt_top
  have hsum : ∀ᵐ η ∂P, Summable fun i => F i η := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) he.ne, ae_all_iff.mpr hn] with η hη hn'
    exact (ENNReal.summable_toReal hη.ne).congr fun i => ENNReal.toReal_ofReal (hn' i)
  refine ⟨hsum, ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1), ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (show 0 ≤ᵐ[P] (fun η => ∑' i, F i η)
      from (ae_all_iff.mpr hn).mono fun η hη => tsum_nonneg hη)]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) he
    filter_upwards [hsum,ae_all_iff.mpr hn] with η hη hn'
    exact ENNReal.ofReal_tsum_of_nonneg hn' hη
  · refine hasSum_integral_of_summable_integral_norm hi (hs.congr ?_)
    intro i
    apply integral_congr_ae
    filter_upwards [hn i] with η hη
    exact (Real.norm_of_nonneg hη).symm

theorem finite_variance {s : Finset ι} (hi : iIndepFun Y P)
    (hl : ∀ i, MemLp (Y i) 2 P) {B : ℝ} (hb : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
    (π : ι → ℝ) :
    let X := fun η => ∑ i ∈ s, π i * Y i η
    (∫ η, (X η - ∫ ξ, X ξ ∂P)^2 ∂P) ≤ B * ∑ i ∈ s, π i ^ 2 := by
  let F (i : ι) := fun η => π i * Y i η
  have hl' (i) : MemLp (F i) 2 P := (hl i).const_mul _
  have hind : iIndepFun F P := hi.comp (fun i y => π i * y) (fun i => measurable_const.mul measurable_id)
  have hv := IndepFun.variance_sum (s := s) (X := F) (fun i _ => hl' i)
    (fun i _ j _ h => hind.indepFun h)
  rw [variance_eq_integral (memLp_finsetSum' s (fun i _ => hl' i)).aemeasurable] at hv
  simp only [Finset.sum_apply] at hv
  refine hv.trans_le ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [F]
  rw [variance_const_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left ((variance_le_expectation_sq (hl i).aestronglyMeasurable).trans (hb i))
    (sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem square_fatou [Countable ι] {F : Finset ι → Ω → ℝ} {f : Ω → ℝ}
    (hi : ∀ s, Integrable (fun η => F s η ^ 2) P)
    (hm : AEStronglyMeasurable f P)
    (ht : ∀ᵐ η ∂P, Tendsto (fun s => F s η) atTop (𝓝 (f η)))
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ s, (∫ η, F s η ^ 2 ∂P) ≤ D) :
    Integrable (fun η => f η ^ 2) P ∧ (∫ η, f η ^ 2 ∂P) ≤ D := by
  let G := fun s η => ENNReal.ofReal (F s η ^ 2)
  have hle : (∫⁻ η, ENNReal.ofReal (f η ^ 2) ∂P) ≤ ENNReal.ofReal D := by
    have he : (fun η => ENNReal.ofReal (f η ^ 2)) =ᵐ[P] fun η =>
        liminf (fun s => G s η) atTop :=
      ht.mono fun η h => (ENNReal.tendsto_ofReal (h.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (f := G) (fun s => (hi s).aemeasurable.ennreal_ofReal)).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro b h
    obtain ⟨s,hs⟩ := h.exists
    refine hs.trans ?_
    dsimp only [G]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi s) (Eventually.of_forall fun η => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb s)
  have hnn : 0 ≤ᵐ[P] (fun η => f η ^ 2) := Eventually.of_forall fun η => sq_nonneg _
  have hf : Integrable (fun η => f η ^ 2) P :=
    ⟨hm.pow _, (hasFiniteIntegral_iff_ofReal hnn).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hf, (ENNReal.ofReal_le_ofReal_iff hd).mp
    ((ofReal_integral_eq_lintegral_ofReal hf hnn).trans_le hle)⟩

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
