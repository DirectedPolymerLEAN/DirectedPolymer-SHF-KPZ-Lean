module
public import DirectedPolymer.HigherMoments.Proofs.Critical.ModelComparison
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyCanonical
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion
public import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic
public import DirectedPolymer.StrongDisorderGap.NormalizedPointToPointPartitionFunctionSupremum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Common field law and endpoint suprema. Compare the private Path Overlap Lean
project, StrongDisorderThreshold/EndpointTailLaw. Here the walk can have arbitrary
support. The shifted field has the canonical joint law by IdentDistrib.pi. -/
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (h : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

/-- Translating all destinations merely reindexes their countable supremum. -/
lemma restart_endpoint_shift (η : ℕ+ × LatticeSite d → ℝ) (m L : ℕ) (x : LatticeSite d) :
    normalizedPointToPointPartitionFunctionSupremum p ν β h (environmentShift m x η) 0 L 0 =
      normalizedPointToPointPartitionFunctionSupremum p ν β h η m L x := by
  unfold normalizedPointToPointPartitionFunctionSupremum
  apply iSup_congr
  intro j
  refine Eq.trans (iSup_congr fun y => ?_) ((Equiv.addLeft x).iSup_comp)
  simpa only [Equiv.coe_addLeft, Nat.add_zero, Nat.zero_add, add_zero] using
    (normalizedPartitionFunctions_environmentShift p ν β h η m x 0 j.val (Nat.zero_le _) 0 y).1

lemma restart_endpoint_measurable (m L : ℕ) (x : LatticeSite d) :
    Measurable (fun η => normalizedPointToPointPartitionFunctionSupremum p ν β h η m L x) := by
  apply Measurable.iSup
  intro j
  apply Measurable.iSup
  intro y
  exact (normalized_partitionFunctions_measurable p ν β h
    (fun i (η : ℕ+ × LatticeSite d → ℝ) => η i) m (m + j.val) (Nat.le_add_right m _)
    (fun i _ _ => measurable_pi_apply i) x).1 y

lemma restart_plane_measurable (m L : ℕ) (x : LatticeSite d) :
    Measurable (fun η => normalizedPointToPlanePartitionFunctionSupremum p ν β h η m L x) := by
  apply Measurable.iSup
  intro j
  exact (normalized_partitionFunctions_measurable p ν β h
    (fun i (η : ℕ+ × LatticeSite d → ℝ) => η i) m (m + j.val) (Nat.le_add_right m _)
    (fun i _ _ => measurable_pi_apply i) x).2

lemma restart_plane_shift (η : ℕ+ × LatticeSite d → ℝ) (m L : ℕ) (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunctionSupremum p ν β h (environmentShift m x η) 0 L 0 =
      normalizedPointToPlanePartitionFunctionSupremum p ν β h η m L x := by
  unfold normalizedPointToPlanePartitionFunctionSupremum
  apply iSup_congr
  intro j
  simpa only [Nat.add_zero, Nat.zero_add, add_zero] using
    (normalizedPartitionFunctions_environmentShift p ν β h η m x 0 j.val (Nat.zero_le _) 0 0).2

include hi hl

lemma restart_field_law (m : ℕ) (x : LatticeSite d) :
    IdentDistrib (fun η => environmentShift m x (fun i => ω i η)) id P
      (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  obtain ⟨hi', hl'⟩ := HigherMoments.Critical.shifted_iid ν P ω hi hl m x
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  exact IdentDistrib.pi (fun j => (hl' j).trans (hlQ j).symm) hi' hiQ

lemma restart_endpoint_law (m L : ℕ) (x : LatticeSite d) :
    IdentDistrib
      (fun η => normalizedPointToPointPartitionFunctionSupremum p ν β h (fun i => ω i η) m L x)
      (fun η => normalizedPointToPointPartitionFunctionSupremum p ν β h η 0 L 0)
      P (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  have H := (restart_field_law ν P ω hi hl m x).comp (restart_endpoint_measurable p ν β h 0 L 0)
  simpa only [Function.comp_def, restart_endpoint_shift, id_eq] using H

lemma restart_plane_law (m L : ℕ) (x : LatticeSite d) :
    IdentDistrib
      (fun η => normalizedPointToPlanePartitionFunctionSupremum p ν β h (fun i => ω i η) m L x)
      (fun η => normalizedPointToPlanePartitionFunctionSupremum p ν β h η 0 L 0)
      P (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  have H := (restart_field_law ν P ω hi hl m x).comp (restart_plane_measurable p ν β h 0 L 0)
  simpa only [Function.comp_def, restart_plane_shift, id_eq] using H

lemma restart_all_endpoints_law (m : ℕ) (x : LatticeSite d) :
    IdentDistrib
      (fun η => ⨆ L : ℕ,
        normalizedPointToPointPartitionFunctionSupremum p ν β h (fun i => ω i η) m L x)
      (fun η => ⨆ L : ℕ, normalizedPointToPointPartitionFunctionSupremum p ν β h η 0 L 0)
      P (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  have H := (restart_field_law ν P ω hi hl m x).comp
    (Measurable.iSup (fun L => restart_endpoint_measurable p ν β h 0 L 0))
  simpa only [Function.comp_def, restart_endpoint_shift, id_eq] using H

lemma restart_plane_time_law (m s : ℕ) (x : LatticeSite d) :
    IdentDistrib
      (fun η => normalizedPointToPlanePartitionFunction p ν β h (fun i => ω i η)
        m (m+s) (Nat.le_add_right _ _) x)
      (fun η => normalizedPointToPlanePartitionFunction p ν β h η 0 s (Nat.zero_le _) 0)
      P (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) := by
  have hm := (normalized_partitionFunctions_measurable p ν β h
    (fun i (η : ℕ+ × LatticeSite d → ℝ) => η i) 0 s (Nat.zero_le _)
    (fun i _ _ => measurable_pi_apply i) 0).2
  have H := (restart_field_law ν P ω hi hl m x).comp hm
  have heq (η : ℕ+ × LatticeSite d → ℝ) :=
    (normalizedPartitionFunctions_environmentShift p ν β h η m x 0 s (Nat.zero_le _) 0 0).2
  simpa only [Function.comp_def, id_eq, heq, Nat.add_zero, add_zero] using H

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
