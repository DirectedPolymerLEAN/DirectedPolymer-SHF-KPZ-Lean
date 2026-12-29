module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultA1
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB5
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem A2 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (_hβ : β ≠ 0)
  (_hG : referenceWalkCollisionGreenFunction p = ∞) (x : LatticeSite d),
  StrongDisorder p ν β hExp P ω x
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl hn hb hg x
  obtain ⟨f,hm,hf,hlf,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  apply (CriticalInverseTemperature.phases_congr p ν β e P ω f he x).2.mpr
  apply (strongDisorder_iff_tendsto_lintegral_min_one_zero p ν β e P f hf hlf x).mpr
  have h := ENNReal.tendsto_ofReal (A1 p ν β e P f hf hlf hn hb hg 0 x (1/2) (by norm_num)
    (by norm_num))
  rw [ENNReal.ofReal_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  simp only [zero_add]
  have hfin := (normalizedPointToPlanePartitionFunction_first_moment p ν β e P f hm hf hlf
    0 n (Nat.zero_le _) x).2.2
  have hi' := (B5 p ν β e P f hf hlf hn hb 0 n (Nat.zero_le _) x (1/2)
    (by norm_num) (by norm_num)).1
  rw [ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all P (fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _))]
  apply lintegral_mono_ae
  filter_upwards [hfin] with η hη
  let z := normalizedPointToPlanePartitionFunction p ν β e (fun j => f j η) 0 n (Nat.zero_le _) x
  change min z 1 ≤ ENNReal.ofReal (Real.rpow z.toReal (1 / 2))
  rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
  have h0 := ENNReal.toReal_nonneg (a := z)
  rcases le_total z.toReal 1 with hz|hz
  · apply (min_le_left _ _).trans
    exact (ENNReal.ofReal_toReal hη).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((Real.le_sqrt h0 h0).mpr (by nlinarith)))
  · apply (min_le_right _ _).trans
    exact ENNReal.ofReal_one.symm.le.trans
      (ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr hz))

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
