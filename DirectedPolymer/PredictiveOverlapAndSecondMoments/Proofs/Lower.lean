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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.TestFunction
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

set_option maxHeartbeats 900000 in
theorem weightedMean_neg_log_expectation_ge : (
∀ (a B : ℝ) (ha : 0 < a) (hB : 1 ≤ B)
  {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hIndep : iIndepFun Y P)
  (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1)
  (hY2 : ∀ i, Integrable (fun η => Y i η ^ 2) P)
  (hB2 : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
  (hLog2 : ∀ i, Integrable (fun η => (max 0 (-Real.log (Y i η))) ^ 2) P)
  (hBL : ∀ i, (∫ η, (max 0 (-Real.log (Y i η))) ^ 2 ∂P) ≤ B)
  (haY : ∀ i, a ≤ ∫ η, max 0 (Y i η - 1) ∂P),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  (a ^ 2 / 4) * (∑' i, π i ^ 2) ≤ -(∫ η, Real.log (Z η) ∂P)
) := by
  intro a B ha hB ι _ Ω _ P _ π hp hs Y hi hy hint hmean hy2 hby hl2 hbl haY Z
  obtain ⟨_,_,hu⟩ := weightedMean_log_expectation_and_second_moment_le.{u,v} B hB
  obtain ⟨hzs,hl,_⟩ := hu P π hp hs Y hi hy hint hmean hy2 hby hl2 hbl
  obtain ⟨_,hz,he,_⟩ := mixture_moments hp hs hi
    (fun i => (hy i).mono fun _ h => h.le) hint hy2 hB hby
  have h1 : (∫ η, Z η ∂P) = 1 := by
    simp_rw [hmean, mul_one] at he
    exact he.unique hs
  have ha1 : a ≤ 1 := by
    have hn : Nonempty ι := by
      by_contra! h
      have ht := hs.tsum_eq
      simp at ht
    obtain ⟨i⟩ := hn
    refine (haY i).trans ((integral_mono_ae ?_ (hint i) ?_).trans_eq (hmean i))
    · by_contra hni
      have h := haY i
      rw [integral_undef hni] at h
      exact ha.not_ge h
    · filter_upwards [hy i] with η hη
      exact max_le hη.le (sub_le_self _ zero_le_one)
  let D := fun i η => if 1 < Y i η then (1:ℝ) else 0
  have hiD : iIndepFun D P := hi.comp (fun _ x => if 1 < x then (1:ℝ) else 0)
    (fun _ => measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
  have hb (i η) : D i η ∈ Set.Icc (0:ℝ) 1 := by dsimp [D]; split <;> simp
  have hm (i) : AEMeasurable (D i) P :=
    (show Measurable (fun x => if (1:ℝ) < x then (1:ℝ) else 0) from
      measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const).comp_aemeasurable
        (hint i).aemeasurable
  have hn (i η) : ‖D i η‖ ≤ 1 := by rw [Real.norm_of_nonneg (hb i η).1]; exact (hb i η).2
  have hL (i) : MemLp (D i) 2 P := MemLp.of_bound (hm i).aestronglyMeasurable 1
    (Eventually.of_forall (hn i))
  have hD (i) := (hL i).integrable (by norm_num)
  have h2 (i) : (∫ η, D i η ^ 2 ∂P) ≤ 1 := by
    have hle : ∀ η, D i η ^ 2 ≤ (1:ℝ) := fun η => by dsimp [D]; split <;> simp
    simpa using integral_mono (hL i).integrable_sq (integrable_const _) hle
  have hz' : Integrable Z P := hz
  have hdz (i) : Integrable (fun η => D i η * Z η) P :=
    hz'.bdd_mul (hD i).1 (Eventually.of_forall (hn i))
  apply le_of_tendsto ((weight_sq hp hs).hasSum.mul_left (a^2/4))
  refine Eventually.of_forall fun s => ?_
  rw [← Finset.mul_sum]
  let X (η : Ω) := ∑ i ∈ s, π i * D i η
  have hx : Integrable X P := integrable_finsetSum s (fun i _ => (hD i).const_mul _)
  have hxz : (fun η => X η * Z η) = fun η => ∑ i ∈ s, π i * (D i η * Z η) := by
    ext η; dsimp [X]; rw [Finset.sum_mul]; simp only [mul_assoc]
  refine lower_by_test hz' h1 (hzs.mono fun _ h => h.2) hl hx ?_ ?_ ha ha1 ?_
    (by simpa only [one_mul] using finite_variance (s := s) hiD hL h2 π)
  · refine Eventually.of_forall fun η => ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hb i η).1,?_⟩
    exact (Finset.sum_le_sum (s := s) fun i _ =>
      mul_le_of_le_one_right (hp i) (hb i η).2).trans
      ((hs.summable.sum_le_tsum s (fun i _ => hp i)).trans_eq hs.tsum_eq)
  · rw [hxz]
    exact integrable_finsetSum s (fun i _ => (hdz i).const_mul _)
  · rw [hxz]
    dsimp only [X]
    rw [integral_finsetSum s (fun i _ => (hdz i).const_mul (π i)),
        integral_finsetSum s (fun i _ => (hD i).const_mul (π i)),
        ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_const_mul,integral_const_mul]
    have hi' : (∫ η, D i η * Z η ∂P) =
        (∫ η, D i η ∂P) + π i * ∫ η, max 0 (Y i η - 1) ∂P :=
      threshold hp hs hi hy hint hmean i (D i) (fun _ => rfl) (hD i) (hb i)
    rw [hi']
    linarith only [mul_le_mul_of_nonneg_left (haY i) (sq_nonneg (π i))]

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
