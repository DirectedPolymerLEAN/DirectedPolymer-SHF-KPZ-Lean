module

public import DirectedPolymer.FreeEnergy
import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
import DirectedPolymer.FreeEnergy.Proofs.Concentration.TrajectoryLaw
import DirectedPolymer.Frozen.DisorderPhases.EnvironmentShiftPreservesIidLaw
import DirectedPolymer.Frozen.DisorderPhases.NormalizedPartitionFunctionsEnvironmentShift
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.L2AndConcentration.Proofs
public section

/-- Represent one interval using a measurable iid field starting at time zero.
The equality holds on the joint event of equality of all disorder coordinates. -/
theorem normalized_interval_measurable_version {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    ∃ f : (ℕ+ × LatticeSite d) → Ω → ℝ, (∀ j, Measurable (f j)) ∧
      iIndepFun f P ∧ (∀ j, IdentDistrib (f j) id P ν) ∧
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m n hmn x) =ᵐ[P]
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) 0 (n - m) (Nat.zero_le _) x) := by
  obtain ⟨g, hg, hi, hl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hLaw hIndep
  have hs := environmentShift_preserves_iid_law ν P g hg hi hl m 0
  refine ⟨_, hs.1, hs.2.1, hs.2.2.1, ?_⟩
  filter_upwards [he] with η hη
  rw [show (fun j => ω j η) = (fun j => g j η) from funext hη]
  have ht := (normalizedPartitionFunctions_environmentShift p ν β hExp
    (fun j => g j η) m 0 0 (n - m) (Nat.zero_le _) x 0).2
  simpa only [Nat.add_zero, Nat.add_sub_of_le hmn, zero_add] using ht.symm

/-- At zero inverse temperature the trajectory sum reduces to the mass of the walk. -/
theorem normalized_zero_beta {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hExp : Integrable (fun r : ℝ => Real.exp (0 * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (n : ℕ) :
    normalizedPointToPlanePartitionFunction p ν 0 hExp ω 0 n (Nat.zero_le _) x = 1 := by
  rw [FreeEnergy.normalized_partition_trajectory_sum]
  simp only [zero_mul, cgf_zero, mul_zero, sub_zero, Real.exp_zero, ENNReal.ofReal_one,
    mul_one, PMF.tsum_coe]

/-- The log integrability estimate uses only the first moment of the scaled disorder. -/
theorem normalized_interval_log_integrable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hInt : Integrable (fun r : ℝ => β * r) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    let W : Ω → ℝ≥0∞ := fun η =>
      normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x
    (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧ Integrable (fun η => Real.log (W η).toReal) P := by
  intro W
  obtain ⟨f, _, hi, hl, he⟩ :=
    normalized_interval_measurable_version p ν β hExp P ω hIndep hLaw m n hmn x
  let V : Ω → ℝ≥0∞ := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => f j η) 0 (n - m) (Nat.zero_le _) x
  change W =ᵐ[P] V at he
  have hv : (∀ᵐ η ∂P, 0 < V η ∧ V η < ⊤) ∧ Integrable (fun η => Real.log (V η).toReal) P := by
    by_cases hβ : β = 0
    · subst β
      simp only [V, normalized_zero_beta, zero_lt_one, ENNReal.one_lt_top, and_self,
        eventually_true, ENNReal.toReal_one, Real.log_one, integrable_const]
    · have ha : Integrable (fun r : ℝ => |r|) ν :=
        ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hβ) id).mp hInt).abs
      have ht := normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
        p ν β hExp ha P f hl hi
      exact ⟨ht.1.mono fun _ h => h x (n - m), ht.2 x (n - m)⟩
  refine ⟨?_, hv.2.congr ?_⟩
  · filter_upwards [he, hv.1] with η hη h
    rwa [hη]
  · filter_upwards [he] with η hη
    rw [hη]

end
end DirectedPolymer.Internal.L2AndConcentration.Proofs
