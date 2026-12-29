-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import DirectedPolymer.L2AndConcentration.Providers.A2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  (⨆ k : ℕ, M k) < ⊤ →
    (∫⁻ η, (Wlim η) ^ 2 ∂P) = (⨆ k : ℕ, M k) ∧
    ∀ k : ℕ, (∫⁻ η, ENNReal.ofReal
      (((Wlim η).toReal - (W k η).toReal) ^ 2) ∂P) + M k = (⨆ j : ℕ, M j)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.L2AndConcentration.Providers.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
