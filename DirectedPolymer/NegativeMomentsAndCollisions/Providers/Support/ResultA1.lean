module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.AverageInverse
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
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

theorem A1 : (
∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (hPos : ∀ᵐ y ∂μ, 0 < y) (hInt : Integrable id μ) (hMean : (∫ y, y ∂μ) = 1)
  (q : ℝ) (hq : 0 < q) (hNeg : Integrable (fun y : ℝ => y ^ (-q)) μ),
  ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ι → Ω → ℝ)
    (hIndep : iIndepFun Y P) (hLaw : ∀ i, IdentDistrib (Y i) id P μ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hSum : HasSum a 1),
    let S := fun ζ => ∑' i, a i * Y i ζ
    (∀ᵐ ζ ∂P, HasSum (fun i => a i * Y i ζ) (S ζ) ∧ 0 < S ζ) ∧
    Integrable (fun ζ => (S ζ) ^ (-q)) P ∧
    Integrable (fun ζ => (Real.sqrt (S ζ) - 1)^2) P ∧
    (∫ ζ in {η | S η ≤ 1 / 4}, (S ζ) ^ (-q) ∂P) ≤
      C * ∫ ζ, (Real.sqrt (S ζ) - 1)^2 ∂P
) := by
  intro μ hμ hpos hint hmean q hq hneg
  obtain ⟨K,g,hK,hg,hgi,hgz,hlo,hhi⟩ := centered_low hneg
  let C := (K + (1 / 4 : ℝ) ^ (-q)) * 16
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro ι hι Ω m P hP Y hi hl a ha hs S
  obtain ⟨f,hm,hf,hfL,he⟩ := FreeEnergy.exists_measurable_iid_version P μ Y hl hi
  let R := fun z => ∑' i, a i * f i z
  have hR : Measurable R := Measurable.tsum fun i => (hm i).const_mul _
  have hp : ∀ᵐ z ∂P, ∀ i, 0 < f i z :=
    ae_all_iff.mpr fun i => (hfL i).symm.ae_snd (p := fun y => 0 < y) measurableSet_Ioi hpos
  obtain ⟨hr,hri,_⟩ := average_sum ha hs f hp (fun i => (hfL i).integrable_iff.mpr hint)
    1 (fun i => (hfL i).integral_eq.trans hmean)
  have hroot := (sqrt_square_int hri (hr.mono fun _ h => h.2)).1
  have hn (i) : IdentDistrib (fun z => f i z ^ (-q)) (fun y => y ^ (-q)) P μ :=
    (hfL i).comp (measurable_id.pow_const (-q))
  have hne (i) := (hn i).integrable_iff.mpr hneg
  have hsmall (i) : (∫ z in {t | R t ≤ 1 / 4}, f i z ^ (-q) ∂P) ≤
      C * ∫ z, (Real.sqrt (R z) - 1)^2 ∂P :=
    low_integral hq hK hlo hhi hg hm hf ha hs hR (hr.mono fun _ h => h.1) hroot i
      (hp.mono fun _ h => h i) (hne i) (((hfL i).comp hg).integrable_iff.mpr hgi)
      (((hfL i).comp hg).integral_eq.trans_le hgz)
  obtain ⟨hI,hB⟩ := average_inverse q hq ha hs hp hR hr hne _
    (fun i => (hn i).integral_eq) _ hsmall
  have heq : S =ᵐ[P] R := he.mono fun z hz => by simp only [S,R,hz]
  have hiq : (fun z => S z ^ (-q)) =ᵐ[P] fun z => R z ^ (-q) :=
    heq.mono fun z hz => by simp only [hz]
  have hd : (fun z => (Real.sqrt (S z) - 1)^2) =ᵐ[P] fun z => (Real.sqrt (R z) - 1)^2 :=
    heq.mono fun z hz => by simp only [hz]
  refine ⟨?_,hI.congr hiq.symm,hroot.congr hd.symm,?_⟩
  · filter_upwards [hr,he,heq] with z hz h h'
    simpa only [h,h'] using hz
  · have hset : {t | S t ≤ 1 / 4} =ᵐ[P] {t | R t ≤ 1 / 4} := by
      filter_upwards [heq] with z hz
      simp [hz]
    rw [setIntegral_congr_set hset, integral_congr_ae (ae_restrict_of_ae hiq), integral_congr_ae hd]
    exact hB

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
