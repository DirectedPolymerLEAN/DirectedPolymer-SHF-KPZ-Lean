module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.SingleTime
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofB3
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open OverlapAndLayerRemoval.Proofs

theorem tendsto_expected_full_path_overlap_zero_of_weakDisorder : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  WeakDisorder p ν β hExp P ω x →
  let M : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, M N η ∂P) atTop (𝓝 0)
) := by
  intro ν _ β hExp Y hne d Ω _ p P _ ω hIndep hLaw x hwk M
  obtain ⟨hf, hi, ht⟩ := tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder
    ν β hExp hne p P ω hIndep hLaw x hwk
  let w := fun η => gibbsFactor β (fun j => ω j η)
  have hw (j) : AEMeasurable (fun η => (w η j).val) P :=
    ((hLaw j).aemeasurable_fst.const_mul β).exp
  let u : ℕ+ → Ω → ℝ := fun k η =>
    ⨆ N : {N : ℕ // (k : ℕ) ≤ N},
      if h : pointToPlanePartitionFunction p (w η) 0 N.val (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N.val (Nat.zero_le _) x h k k
          (Nat.zero_le _) le_rfl N.property
      else 0
  have hu (k : ℕ+) (η : Ω) : 0 ≤ u k η :=
    ((single_time_sup_bounds p P w hw x k).2 η).1
  have hM (N : ℕ+) : Integrable (M N) P :=
    integrable_interval_overlap p P w hw 0 N (Nat.zero_le _) x 1 N (Nat.zero_le _)
      N.property le_rfl
  have bounds (N : ℕ+) (η : Ω) : 0 ≤ M N η ∧
      M N η ≤ (∑ i ∈ Finset.range (N : ℕ), u ⟨i+1,Nat.zero_lt_succ _⟩ η) / (N : ℝ) := by
    by_cases h : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞
    · change 0 ≤ (if h : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x h
          1 N (Nat.zero_le _) N.property le_rfl else 0) ∧ _
      unfold M
      simp only [w] at h ⊢
      simp only [dite_eq_left h]
      refine ⟨(conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η)
        0 N (Nat.zero_le _) x h 1 N (Nat.zero_le _) N.property le_rfl).2.1, ?_⟩
      apply full_overlap_le_average p (w η) x N h
        (fun i => u ⟨i+1,Nat.zero_lt_succ _⟩ η) (fun i => hu _ η)
      intro k hk hkN
      let j : ℕ+ := ⟨k,hk⟩
      have hej : (⟨k-1+1,Nat.zero_lt_succ _⟩ : ℕ+) = j :=
        Subtype.ext (Nat.sub_add_cancel hk)
      rw [hej]
      let v (n : {n : ℕ // (j : ℕ) ≤ n}) :=
        if f : pointToPlanePartitionFunction p (w η) 0 n.val (Nat.zero_le _) x ≠ ∞ then
          expectedIntervalOverlap p (w η) 0 n.val (Nat.zero_le _) x f j j
            (Nat.zero_le _) le_rfl n.property else 0
      have hb : BddAbove (Set.range v) := by
        refine ⟨1,Set.forall_mem_range.mpr fun n => ?_⟩
        unfold v
        split_ifs with h'
        · exact (conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η)
            0 n.val (Nat.zero_le _) x h' j j (Nat.zero_le _) le_rfl n.property).2.2
        · exact zero_le_one
      refine le_ciSup_of_le hb ⟨N,hkN⟩ ?_
      dsimp only [v,j,w]
      rw [dite_eq_left h]
      exact le_rfl
    · unfold M
      simp only [w] at h
      simp only [dite_eq_right h]
      exact ⟨le_rfl, div_nonneg (Finset.sum_nonneg fun _ _ => hu _ η) (Nat.cast_nonneg _)⟩
  refine ⟨hf,hM,?_⟩
  have hlim := positive_index_average_zero (fun k => ∫ η, u k η ∂P) ht
  refine squeeze_zero (fun N => integral_nonneg fun η => (bounds N η).1) (fun N => ?_) hlim
  let f (i : ℕ) : Ω → ℝ := u ⟨i+1,Nat.zero_lt_succ _⟩
  have hii (i : ℕ) : Integrable (f i) P := hi _
  have hsum : Integrable (fun η => ∑ i ∈ Finset.range (N : ℕ), f i η) P :=
    integrable_finsetSum _ fun i _ => hii i
  have hle := integral_mono (hM N) (hsum.div_const (N : ℝ)) (fun η => (bounds N η).2)
  simp only [integral_div, integral_finsetSum _ (fun i _ => hii i)] at hle
  exact hle

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
