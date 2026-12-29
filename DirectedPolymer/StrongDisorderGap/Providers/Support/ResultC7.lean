module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC6
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem C7 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hAbs : Integrable (fun r : ℝ => |r|) ν) (x : LatticeSite d) (_hβ : 0 ≤ β)
  (_hc : ENNReal.ofReal β = criticalInverseTemperature (simpleSymmetricStepDistribution d) ν),
  WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x
) := by
  intro d Ω _ ν _ β e P _ ω hi hl hAbs x hβ hc
  let p := simpleSymmetricStepDistribution d
  apply (CriticalInverseTemperature.weak_iff_not_strong p ν β e P ω hi hl x).mpr
  intro hs
  have h := (C6 ν β e P ω hi hl hAbs x hβ).mp hs
  exact h.ne (normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature p ν hAbs β hβ e hc.le)

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
