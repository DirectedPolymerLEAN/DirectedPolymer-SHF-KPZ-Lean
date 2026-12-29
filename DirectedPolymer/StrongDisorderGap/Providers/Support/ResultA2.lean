module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartStep
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Apply the crossing argument on the canonical product. All three probabilities
have the correct law even when the given coordinates are only a.e. measurable. -/
theorem A2 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d) (L₁ L₂ : ℕ) (a b : ℝ≥0∞),
  let R := fun (L : ℕ) (a : ℝ≥0∞) =>
    P {η | a < normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}
  R L₁ a * R L₂ b ≤ R (L₁ + L₂) (a * b)
) := by
  intro d Ω _ p ν _ β h P _ ω hi hl m x L₁ L₂ a b R
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  have heq (L : ℕ) (r : ℝ≥0∞) : R L r =
      Q {η | r < normalizedPointToPointPartitionFunctionSupremum p ν β h η 0 L 0} :=
    (restart_endpoint_law p ν β h P ω hi hl m L x).measure_mem_eq
      (s := Set.Ioi r) measurableSet_Ioi
  rw [heq, heq, heq]
  exact restart_step_measurable p ν β h Q X hiQ hlQ (fun j => measurable_pi_apply j)
    0 0 L₁ L₂ a b

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
