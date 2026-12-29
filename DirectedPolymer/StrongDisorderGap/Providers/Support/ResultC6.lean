module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC2
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenLow
public import DirectedPolymer.ShortBlockTails.Proofs.Simple
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import DirectedPolymer.Frozen.CollisionSecondMoments.SecondMomentWeakDisorderCriterion
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem C6 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν) (x : LatticeSite d) (_hβ : 0 ≤ β),
  let p := simpleSymmetricStepDistribution d
  StrongDisorder p ν β hExp P ω x ↔ normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d Ω _ ν _ β e P _ ω hi hl hAbs x _ p
  refine ⟨fun hStrong => ?_, strongDisorder_of_normalizedFreeEnergy_neg p ν β e hAbs P ω hl hi x⟩
  apply C2 p ν β e P ω hi hl hAbs (ShortBlockTails.Proofs.stepMoment d) x hStrong
  by_cases h : 3 ≤ (d : ℕ)
  · exact simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder h ν β e P ω hi hl x hStrong
  have hpos : normalizedDisorderWeightVariance ν β e ≠ 0 := by
    intro h0
    have hsmall : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1 :=
      by rw [h0, zero_mul]; exact zero_lt_one
    let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
    have hw := (normalizedPointToPlane_second_moment_bound_and_weakDisorder p ν β e Q X
      (fun j => measurable_pi_apply j) hiQ hlQ hsmall 0).2.2
    exact (CriticalInverseTemperature.weak_iff_not_strong p ν β e P ω hi hl x).mp
      ((disorderPhases_iff_canonical p ν β e P ω hi hl x).1.mpr hw) hStrong
  rw [show referenceWalkCollisionGreenFunction p = ⊤ from green_low (lt_of_not_ge h),
    ENNReal.mul_top hpos]
  exact ENNReal.one_lt_top

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
