module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

lemma log_plane_law {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ha : Integrable (fun r : ℝ => |r|) ν) :
    let μ := normalizedPointToPlanePartitionFunctionLaw p ν β e
    (∀ n, Integrable Real.log (μ n)) ∧
    Tendsto (fun N : ℕ+ => (∫ w, Real.log w ∂μ N) / (N : ℝ)) atTop
      (𝓝 (normalizedFreeEnergy p ν β e ha)) := by
  intro μ
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  obtain ⟨hl, hi⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  let U := fun (n : ℕ) (η : ℕ+ × LatticeSite d → ℝ) =>
    (normalizedPointToPlanePartitionFunction p ν β e η 0 n (Nat.zero_le _) 0).toReal
  have hm (n : ℕ) : Measurable (U n) :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β e Q (fun j η => η j)
      (fun i => measurable_pi_apply i) hi hl 0 n (Nat.zero_le _) 0).1.ennreal_toReal
  have hm' : Measurable Real.log := by fun_prop
  constructor
  · intro n
    exact (integrable_map_measure hm'.aestronglyMeasurable (hm n).aemeasurable).mpr
      ((normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
        p ν β e ha Q _ hl hi).2 0 n)
  · refine ((normalizedFreeEnergy_characterization p ν β e ha Q _ hl hi).1 0).congr' ?_
    refine Eventually.of_forall fun n => ?_
    change _ = (∫ w, Real.log w ∂Q.map (U n)) / _
    rw [integral_map (hm n).aemeasurable hm'.aestronglyMeasurable]
    rfl

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
