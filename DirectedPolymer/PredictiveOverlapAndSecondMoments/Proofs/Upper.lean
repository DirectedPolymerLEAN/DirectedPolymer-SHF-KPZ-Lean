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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Average
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Scalar
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

set_option maxHeartbeats 900000 in
theorem weightedMean_log_expectation_and_second_moment_le : (
∀ (B : ℝ) (hB : 1 ≤ B),
  ∃ C : ℝ, 0 < C ∧
  ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hIndep : iIndepFun Y P)
  (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1)
  (hY2 : ∀ i, Integrable (fun η => Y i η ^ 2) P)
  (hB2 : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
  (hLog2 : ∀ i, Integrable (fun η => (max 0 (-Real.log (Y i η))) ^ 2) P)
  (hBL : ∀ i, (∫ η, (max 0 (-Real.log (Y i η))) ^ 2 ∂P) ≤ B),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η) ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  Integrable (fun η => (Real.log (Z η)) ^ 2) P ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ C * ∑' i, π i ^ 2 ∧
  (∫ η, (Real.log (Z η)) ^ 2 ∂P) ≤ C * ∑' i, π i ^ 2
) := by
  intro B hB
  have hb : 0 < B := by linarith
  let K := 16*(B^2+1)
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨(K+2)*B, by positivity, ?_⟩
  intro ι _ Ω _ P _ π hp hs Y hi hy hint hmean hy2 hby hl2 hbl Z
  let U (i : ι) (η : Ω) := max 0 (-Real.log (Y i η))
  let L (η : Ω) := ∑' i, π i * U i η
  let m := ∫ η, L η ∂P
  let q := ∑' i, π i^2
  have hu (i) : Integrable (U i) P := by
    have hm : AEMeasurable (U i) P :=
      aemeasurable_const.max (hint i).aemeasurable.log.neg
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hl2 i)).integrable (by norm_num)
  have hiu : iIndepFun U P := hi.comp (fun _ y => max 0 (-Real.log y))
    (fun i => measurable_const.max measurable_id.log.neg)
  obtain ⟨hzs,hz,he,_,hzi,hzv⟩ := mixture_moments hp hs hi
    (fun i => (hy i).mono fun _ h => h.le) hint hy2 hB hby
  obtain ⟨hls,_,_,hm,hli,hlv⟩ := mixture_moments hp hs hiu
    (fun i => Eventually.of_forall fun η => le_max_left _ _) hu hl2 hB hbl
  have h1 : (∫ η, Z η ∂P) = 1 := by
    simp_rw [hmean, mul_one] at he
    exact he.unique hs
  change Integrable (fun η => (Z η - ∫ ξ, Z ξ ∂P)^2) P at hzi
  change (∫ η, (Z η - ∫ ξ, Z ξ ∂P)^2 ∂P) ≤ B * q at hzv
  rw [h1] at hzi hzv
  let R (η : Ω) := K*(Z η - 1)^2 + 2*(L η - m)^2
  have hr : Integrable R P := (hzi.const_mul K).add (hli.const_mul 2)
  have hrb : (∫ η, R η ∂P) ≤ (K+2)*B*q := by
    have hli' : Integrable (fun η => (L η - m)^2) P := hli
    dsimp only [R]
    rw [integral_add (hzi.const_mul _) (hli'.const_mul _), integral_const_mul, integral_const_mul]
    change (∫ η, (L η - m)^2 ∂P) ≤ B*q at hlv
    linarith only [mul_le_mul_of_nonneg_left hzv hk.le, hlv]
  have he' : ∀ᵐ η ∂P, 0 < Z η ∧ Z η - 1 - Real.log (Z η) ≤ R η ∧
      Real.log (Z η)^2 ≤ R η := by
    filter_upwards [hzs,hls,ae_all_iff.mpr hy] with η hη hg hy'
    obtain ⟨hpos,hlog⟩ := log_lower hp hs hy' hη.hasSum hg.hasSum
    exact ⟨hpos,scalar_upper hpos hlog hm⟩
  have hmeas : AEStronglyMeasurable (fun η => Real.log (Z η)) P :=
    hz.aemeasurable.log.aestronglyMeasurable
  have hsq : Integrable (fun η => Real.log (Z η)^2) P := by
    refine hr.mono' (hmeas.pow _) ?_
    filter_upwards [he'] with η hη
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη.2.2
  have hlog := ((memLp_two_iff_integrable_sq hmeas).mpr hsq).integrable (by norm_num)
  refine ⟨hzs.and (he'.mono fun _ h => h.1), hlog, hsq, ?_,
    (integral_mono_ae hsq hr (he'.mono fun _ h => h.2.2)).trans hrb⟩
  have ht : Integrable (fun η => Z η - 1) P := hz.sub (integrable_const _)
  have hu' : (∫ η, Z η - 1 - Real.log (Z η) ∂P) ≤ (K+2)*B*q :=
    (integral_mono_ae (ht.sub hlog) hr (he'.mono fun _ h => h.2.1)).trans hrb
  have hz' : Integrable Z P := hz
  rw [integral_sub ht hlog, integral_sub hz' (integrable_const _), h1, integral_const] at hu'
  simpa only [probReal_univ, one_smul, sub_self, zero_sub] using hu'

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
