module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitComparison
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.GaussianInterval
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open OverlapAndLayerRemoval.Proofs

/-- Control the supremum of visit overlaps at one fixed observation time by
the supremum of the corresponding single-site probabilities. -/
theorem single_time_sup_bounds {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (P : Measure Ω) [IsProbabilityMeasure P]
    (w : Ω → ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (hw : ∀ j, AEMeasurable (fun η => (w η j).val) P) (x : LatticeSite d) (k : ℕ+) :
    let U : Ω → ℝ := fun η =>
      ⨆ N : {N : ℕ // (k : ℕ) ≤ N},
        if h : pointToPlanePartitionFunction p (w η) 0 N.val (Nat.zero_le _) x ≠ ∞ then
          expectedIntervalOverlap p (w η) 0 N.val (Nat.zero_le _) x h
            k k (Nat.zero_le _) le_rfl N.property
        else 0
    let V : Ω → ℝ := fun η =>
      ⨆ N : {N : ℕ // (k : ℕ) ≤ N},
        if h : pointToPlanePartitionFunction p (w η) 0 N.val (Nat.zero_le _) x ≠ ∞ then
          ⨆ y : LatticeSite d, polymerVisitProbability p (w η) 0 N.val (Nat.zero_le _) x h
            ⟨(k : ℕ), Nat.zero_le _, N.property⟩ y
        else 0
    Integrable U P ∧ ∀ η, 0 ≤ U η ∧ U η ≤ V η := by
  intro U V
  let ι := {N : ℕ // (k : ℕ) ≤ N}
  let _ : Nonempty ι := ⟨⟨k, le_rfl⟩⟩
  let u : ι → Ω → ℝ := fun N η =>
    if h : pointToPlanePartitionFunction p (w η) 0 N.val (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N.val (Nat.zero_le _) x h
        k k (Nat.zero_le _) le_rfl N.property
    else 0
  let v : ι → Ω → ℝ := fun N η =>
    if h : pointToPlanePartitionFunction p (w η) 0 N.val (Nat.zero_le _) x ≠ ∞ then
      ⨆ y : LatticeSite d, polymerVisitProbability p (w η) 0 N.val (Nat.zero_le _) x h
        ⟨(k : ℕ), Nat.zero_le _, N.property⟩ y
    else 0
  have hq (N : ι) : Integrable (u N) P :=
    integrable_interval_overlap p P w hw 0 N.val (Nat.zero_le _) x k k
      (Nat.zero_le _) le_rfl N.property
  have hb (η) (N : ι) : 0 ≤ u N η ∧ u N η ≤ v N η ∧ v N η ≤ 1 := by
    unfold u v
    split_ifs with h
    · have hpr := polymerVisitProbability_normalization_and_bounds p (w η)
        0 N.val (Nat.zero_le _) x h ⟨k, Nat.zero_le _, N.property⟩
      exact ⟨(conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η)
        0 N.val (Nat.zero_le _) x h k k (Nat.zero_le _) le_rfl N.property).2.1,
        singleton_le_sup_visit p (w η) N.val x h k N.property,
        Real.iSup_le (fun y => (hpr.2.2 y).2) zero_le_one⟩
    · exact ⟨le_rfl, le_rfl, zero_le_one⟩
  have hn (η) : 0 ≤ U η := Real.iSup_nonneg fun N => (hb η N).1
  have h1 (η) : U η ≤ 1 :=
    Real.iSup_le (fun N => (hb η N).2.1.trans (hb η N).2.2) zero_le_one
  constructor
  · have hm := AEMeasurable.iSup (fun N => (hq N).aemeasurable)
    refine (integrable_const (μ := P) (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all P fun η => by
      change ‖U η‖ ≤ (1 : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hn η)]
      exact h1 η
  · intro η
    have hv : BddAbove (Set.range fun N => v N η) :=
      ⟨1, Set.forall_mem_range.mpr fun N => (hb η N).2.2⟩
    exact ⟨hn η, ciSup_le fun N => (hb η N).2.1.trans (le_ciSup hv N)⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
