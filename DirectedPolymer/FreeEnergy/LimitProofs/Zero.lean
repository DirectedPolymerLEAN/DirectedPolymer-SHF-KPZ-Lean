module

public import DirectedPolymer.FreeEnergy.LimitProofs.Characterization
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

theorem normalizedFreeEnergy_zero_proof : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν),
  normalizedFreeEnergy p ν 0
    (by simpa only [zero_mul, Real.exp_zero] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) ν)) hAbs = 0
) :=
by
  intro d p ν instν hAbs
  let hExp : Integrable (fun r : ℝ => Real.exp (0 * r)) ν :=
    by simpa only [zero_mul, Real.exp_zero] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) ν)
  let P₀ : Measure ((ℕ+ × LatticeSite d) → ℝ) := Measure.infinitePi (fun _ => ν)
  let ω₀ (j : ℕ+ × LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) : ℝ := η j
  have hLaw₀ (j : ℕ+ × LatticeSite d) : IdentDistrib (ω₀ j) id P₀ ν :=
    ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hIndep₀ : iIndepFun ω₀ P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have h := normalizedFreeEnergy_characterization_proof p ν 0 hExp hAbs P₀ ω₀ hLaw₀ hIndep₀
  exact le_antisymm h.2.2.2.1 (by simpa only [zero_mul, cgf_zero, sub_zero] using h.2.2.1)

end
end DirectedPolymer.Internal.FreeEnergyLimits
