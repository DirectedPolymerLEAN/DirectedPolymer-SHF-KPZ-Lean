module

public import DirectedPolymer.FreeEnergy.LimitProofs.Characterization
public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.CountablePaths
import Mathlib.Tactic

/-! Nonincrease of the normalized free energy for arbitrary increment laws.
Finite-coordinate replacement proves the comparison at both endpoint parameters,
then finite-path logarithmic approximation and the established expected limit
pass it to the countable walk and the limiting free energy. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

theorem normalizedFreeEnergy_le_of_temperature_le_proof : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (β₁ β₂ : ℝ) (_hβ₁ : 0 ≤ β₁) (_hβ : β₁ ≤ β₂)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  normalizedFreeEnergy p ν β₂ hExp₂ hAbs ≤
    normalizedFreeEnergy p ν β₁ hExp₁ hAbs
) :=
by
  intro d p ν instν hAbs β₁ β₂ hβ₁ hβ hExp₁ hExp₂
  let P₀ : Measure ((ℕ+ × LatticeSite d) → ℝ) := Measure.infinitePi (fun _ => ν)
  let ω₀ (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) : ℝ := η j
  have hLaw₀ (j : ℕ+ × LatticeSite d) : IdentDistrib (ω₀ j) id P₀ ν :=
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hIndep₀ : iIndepFun ω₀ P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hchar₁ := normalizedFreeEnergy_characterization_proof p ν β₁ hExp₁ hAbs P₀ ω₀ hLaw₀ hIndep₀
  have hchar₂ := normalizedFreeEnergy_characterization_proof p ν β₂ hExp₂ hAbs P₀ ω₀ hLaw₀ hIndep₀
  apply le_of_tendsto_of_tendsto (hchar₂.1 0) (hchar₁.1 0)
  apply Eventually.of_forall
  intro N
  unfold normalizedFiniteFreeEnergy
  exact div_le_div_of_nonneg_right
    (canonical_expected_log_order p ν hAbs β₁ β₂ hβ₁ hβ hExp₁ hExp₂ 0 (N : ℕ))
    (Nat.cast_nonneg (N : ℕ))

end
end DirectedPolymer.Internal.FreeEnergyLimits
