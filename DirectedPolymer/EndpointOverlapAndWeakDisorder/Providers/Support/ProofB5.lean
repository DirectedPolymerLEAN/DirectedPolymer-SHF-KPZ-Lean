module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofB4
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.A3
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open OverlapAndLayerRemoval.Proofs

theorem tendsto_expected_max_interval_overlap_zero_of_weakDisorder : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1),
  WeakDisorder p ν β hExp P ω x →
  let M : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ I : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
            δ * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)},
        expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
          I.val.1 I.val.2 (Nat.zero_le _) I.property.2.1 I.property.2.2.1
    else 0
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, M N η ∂P) atTop (𝓝 0)
) := by
  intro ν _ β hExp Y hne d Ω _ p P _ ω hIndep hLaw x δ hδ hδ' hwk M
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R : ℕ+ → Ω → ℝ := fun N η =>
    if h : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  obtain ⟨hf, hi, ht⟩ :=
    tendsto_expected_full_path_overlap_zero_of_weakDisorder ν β hExp hne p P ω hIndep hLaw x hwk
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
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
