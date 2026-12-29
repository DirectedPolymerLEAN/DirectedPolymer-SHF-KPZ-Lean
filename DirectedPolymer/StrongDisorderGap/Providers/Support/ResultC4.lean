module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem C4 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hβ : 0 ≤ β) (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure),
  normalizedFreeEnergy p ν β hExp hAbs < 0 ↔ criticalInverseTemperature p ν < ENNReal.ofReal β
) := by
  intro d p ν _ β e hβ hAbs hStep
  constructor
  · intro h
    by_contra! hle
    exact h.ne (normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature p ν hAbs β hβ e hle)
  · intro ha
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    obtain ⟨hl, hi⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
    exact (C3 p ν β e Q X hi hl hAbs hStep 0
      (lt_of_le_of_lt (l2CriticalInverseTemperature_le_criticalInverseTemperature p ν) ha)).mp
      (strongDisorder_of_criticalInverseTemperature_lt p ν β e ha Q X hi hl 0)

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
