module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartUnion
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartStep
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Adapted from StrongDisorderThreshold/ShortBlockLaw and ShortBlockUnion in the
private Path Overlap Lean project. Li, Sun, Wei and Zhang, Appendix A, lines
2544–2603. Here a strict crossing of a supremum supplies the site and time. -/
open Set
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (h : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω)
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

lemma restart_positive_window (v a : ℝ≥0∞)
    (ha : a < P {η | v < ⨆ L : ℕ,
      normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 L 0}) :
    ∃ L : ℕ+, a ≤ P {η | v <
      normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 L.val 0} := by
  let S (L : ℕ) : Set Ω := {η | v <
    normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 L 0}
  have hmono : Monotone S := by
    intro M N hMN η hη
    obtain ⟨n, hn, h'⟩ := (restart_crossing_iff p ν β h _ 0 M 0 v).1 hη
    exact (restart_crossing_iff p ν β h _ 0 N 0 v).2 ⟨n, hn.trans hMN, h'⟩
  have hsup : a < ⨆ N, P (S N) := by
    rw [← hmono.measure_iUnion]
    simpa only [S, lt_iSup_iff, ofPred_exists] using ha
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 hsup
  exact ⟨⟨N+1, Nat.succ_pos _⟩, hN.le.trans (measure_mono (hmono (Nat.le_succ N)))⟩

lemma restart_positive_time (N : ℕ+) (u a : ℝ) (hu : 1 < u)
    (hN : ENNReal.ofReal a ≤ P {η | ENNReal.ofReal u <
      normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 N.val 0}) :
    ∃ s : ℕ+, s.val ≤ N.val ∧ ENNReal.ofReal (a / (N.val : ℝ)) ≤
      P {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
        p ν β h (fun j => ω j η) 0 s.val (Nat.zero_le _) 0} := by
  let A (i : Fin N.val) : Set Ω := {η | ENNReal.ofReal u <
    normalizedPointToPlanePartitionFunction p ν β h (fun j => ω j η)
      0 (i.val+1) (Nat.zero_le _) 0}
  have hsub : {η | ENNReal.ofReal u <
      normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 N.val 0}
      ⊆ ⋃ i, A i := by
    intro η hη
    obtain ⟨n, hn, y, hy⟩ :=
      (restart_crossing_iff p ν β h _ 0 N.val 0 (ENNReal.ofReal u)).1 hη
    simp only [Nat.zero_add] at hy
    have hp : ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
        p ν β h (fun j => ω j η) 0 n (Nat.zero_le _) 0 :=
      hy.trans_le (ENNReal.le_tsum (f := normalizedPointToPointPartitionFunction
        p ν β h (fun j => ω j η) 0 n (Nat.zero_le _) 0) y)
    cases n with
    | zero =>
      rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration] at hp
      exact (not_lt_of_ge (ENNReal.ofReal_one.ge.trans (ENNReal.ofReal_le_ofReal hu.le)) hp).elim
    | succ n => exact mem_iUnion.2 ⟨⟨n, hn⟩, hp⟩
  have : Nonempty (Fin N.val) := ⟨⟨0, N.property⟩⟩
  obtain ⟨i, hi⟩ := exists_measure_ge_div_card_of_finite_union P A a
    (hN.trans (measure_mono hsub))
  refine ⟨⟨i.val+1, Nat.succ_pos _⟩, Nat.succ_le_of_lt i.isLt, ?_⟩
  simpa only [A, Fintype.card_fin, PNat.mk_coe] using hi

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
