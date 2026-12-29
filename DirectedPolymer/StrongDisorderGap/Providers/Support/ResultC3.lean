module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC2
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem C3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (x : LatticeSite d) (_hAbove : l2CriticalInverseTemperature p ν < ENNReal.ofReal β),
  StrongDisorder p ν β hExp P ω x ↔ normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl hAbs hStep x ha
  exact ⟨fun h => C2 p ν β e P ω hi hl hAbs hStep x h
    (one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt p ν β e ha),
    strongDisorder_of_normalizedFreeEnergy_neg p ν β e hAbs P ω hl hi x⟩

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
