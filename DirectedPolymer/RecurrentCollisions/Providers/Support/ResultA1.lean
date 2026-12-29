module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.GreenDiverges
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB5
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem A1 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (_hβ : β ≠ 0)
  (_hG : referenceWalkCollisionGreenFunction p = ∞)
  (m : ℕ) (x : LatticeSite d) (θ : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1),
  Tendsto (fun n : ℕ => ∫ η, Real.rpow
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      m (m + n) (Nat.le_add_right m n) x).toReal θ ∂P) atTop (𝓝 0)
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl hn hb hg m x θ ht ht1
  let c := Real.exp (θ / (8 * (1 - θ))) *
    Real.rpow (2 / disorderTiltTotalVariationDistance ν β e) θ
  have h := (tendsto_rpow_neg_atTop (show 0 < θ / 2 by linarith)).comp (green_diverges p hg)
  have h' := h.const_mul c
  rw [mul_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
  · intro n
    exact integral_nonneg fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  · intro n
    have hx := (B5 p ν β e P ω hi hl hn hb m (m+n) (Nat.le_add_right _ _) x θ ht ht1).2
    simpa only [Nat.add_sub_cancel_left, Real.rpow_eq_pow,neg_div,Function.comp_apply,c] using hx

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
