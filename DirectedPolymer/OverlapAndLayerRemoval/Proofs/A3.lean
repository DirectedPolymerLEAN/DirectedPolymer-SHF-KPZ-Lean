module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.A2
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.GaussianInterval
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- The sum on a subinterval is at most the full sum. Its number of
terms is at least δN, so its average is at most the full average divided by δ. -/
theorem interval_overlap_le_full_div {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (x : LatticeSite d) (N : ℕ+)
    (hf : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞)
    (δ : ℝ) (hδ : 0 < δ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hsize : δ * (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ)) :
    expectedIntervalOverlap p w 0 N (Nat.zero_le _) x hf a b (Nat.zero_le _) hab hb ≤
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x hf
        1 N (Nat.zero_le _) N.property le_rfl / δ := by
  let e : ↥(Finset.Icc a b) → ↥(Finset.Icc 1 (N : ℕ)) := fun k =>
    ⟨k.val, Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp k.property).1,
      (Finset.mem_Icc.mp k.property).2.trans hb⟩⟩
  have hinj : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun z : ↥(Finset.Icc 1 (N : ℕ)) => z.val) h)
  unfold expectedIntervalOverlap
  rw [Nat.card_Icc 1, Nat.add_sub_cancel, div_div, mul_comm (N : ℝ)]
  refine div_le_div₀ (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _) ?_
    (mul_pos hδ (Nat.cast_pos.mpr N.property)) hsize
  exact Finset.sum_le_sum_of_injOn e hinj.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => tsum_nonneg fun _ => sq_nonneg _)

theorem tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (hv : 0 < v) (β : ℝ) (hβ : β ≠ 0)
  (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let M : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ I : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
            δ * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)},
        expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
          I.val.1 I.val.2 (Nat.zero_le _) I.property.2.1 I.property.2.2.1
    else 0
  normalizedFreeEnergy p ν β (integrable_exp_mul_gaussianReal β) hAbs = 0 →
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, M N η ∂P) atTop (𝓝 0)
) :=
by
  intro d Ω instΩ p μ v P instP ω hIndep hLaw x hv β hβ δ hδ hδ' ν hAbs M hF
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R : ℕ+ → Ω → ℝ := fun N η =>
    if h : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  obtain ⟨hf, hi, ht⟩ :=
    tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian
      p μ v P ω hIndep hLaw x hv β hβ hF
  have hw (j) : AEMeasurable (fun η => (w η j).val) P :=
    ((hLaw j).aemeasurable_fst.const_mul β).exp
  have hmax (N : ℕ+) :
      Integrable (M N) P ∧ ∀ η, 0 ≤ M N η ∧ M N η ≤ R N η / δ := by
    let ι := {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
      δ * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)}
    have hsize : δ * (N : ℝ) ≤ ((Finset.Icc 1 (N : ℕ)).card : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ'
    let full : ι := ⟨(1, N), le_rfl, N.property, le_rfl, hsize⟩
    have : Nonempty ι := ⟨full⟩
    let q := fun (I : ι) η =>
      if h : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x h
          I.val.1 I.val.2 (Nat.zero_le _) I.property.2.1 I.property.2.2.1
      else 0
    have hq (I : ι) : Integrable (q I) P :=
      integrable_interval_overlap p P w hw 0 N (Nat.zero_le _) x I.val.1 I.val.2
        (Nat.zero_le _) I.property.2.1 I.property.2.2.1
    have he : M N = fun η => ⨆ I : ι, q I η := by
      funext η
      by_cases h : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞
      · unfold w at h
        simp only [M, q, w, ι, dite_eq_left h]
      · unfold w at h
        simp only [M, q, w, dite_eq_right h, ciSup_const]
    rw [he]
    have hb (η : Ω) (I : ι) : 0 ≤ q I η ∧ q I η ≤ R N η / δ := by
      unfold q R
      split_ifs with h
      · exact ⟨(conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η)
          0 N (Nat.zero_le _) x h I.val.1 I.val.2 (Nat.zero_le _)
          I.property.2.1 I.property.2.2.1).2.1,
          interval_overlap_le_full_div p (w η) x N h δ hδ I.val.1 I.val.2
            I.property.1 I.property.2.1 I.property.2.2.1 I.property.2.2.2⟩
      · exact ⟨le_rfl, (zero_div δ).symm.le⟩
    have hs (η : Ω) : 0 ≤ ⨆ I : ι, q I η ∧ (⨆ I : ι, q I η) ≤ R N η / δ := by
      have hbd : BddAbove (Set.range fun I : ι => q I η) :=
        ⟨R N η / δ, Set.forall_mem_range.mpr (fun I => (hb η I).2)⟩
      exact ⟨le_ciSup_of_le hbd full (hb η full).1, ciSup_le fun I => (hb η I).2⟩
    refine ⟨?_, hs⟩
    have hm := AEMeasurable.iSup (fun I => (hq I).aemeasurable)
    refine ((hi N).div_const δ).mono' hm.aestronglyMeasurable (ae_of_all P fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hs η).1]
    exact (hs η).2
  refine ⟨hf, fun N => (hmax N).1, ?_⟩
  have hlim : Tendsto (fun N => (∫ η, R N η ∂P) / δ) atTop (𝓝 0) := by
    rw [← zero_div δ]
    exact ht.div_const δ
  refine squeeze_zero (fun N => integral_nonneg fun η => ((hmax N).2 η).1) (fun N => ?_) hlim
  rw [← integral_div]
  exact integral_mono (hmax N).1 ((hi N).div_const δ) fun η => ((hmax N).2 η).2

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
