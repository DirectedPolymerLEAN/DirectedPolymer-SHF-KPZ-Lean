-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.CollisionSecondMoments

import DirectedPolymer.SharpSecondMoments.Providers.Polymer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

universe u

theorem normalizedPointToPlane_second_moment_limit_and_criterion : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let ρ := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - ρ)⁻¹ ∧
    Tendsto M atTop (𝓝 (1 - ρ)⁻¹) ∧ ((⨆ n : ℕ, M n) < ⊤ ↔ ρ < 1)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.SharpSecondMoments.Providers.normalizedPointToPlane_second_moment_limit_and_criterion
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
