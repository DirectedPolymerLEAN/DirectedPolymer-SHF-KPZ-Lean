-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy
public import Mathlib.Data.Finset.Lattice.Fold

import DirectedPolymer.L2AndConcentration.Providers.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem log_pointToPlanePartitionFunction_centered_eq_normalized : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hInt : Integrable (fun r : ℝ => β * r) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let Z : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x
  let W : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (Z η).toReal
  let H : Ω → ℝ := fun η => Real.log (W η).toReal
  (∀ᵐ η ∂P, 0 < Z η ∧ Z η < ⊤ ∧ 0 < W η ∧ W η < ⊤) ∧
  Integrable F P ∧ Integrable H P ∧
  (∀ᵐ η ∂P, F η = H η + ((n - m : ℕ) : ℝ) * cgf id ν β) ∧
  (∀ᵐ η ∂P, F η - (∫ ξ, F ξ ∂P) = H η - (∫ ξ, H ξ ∂P))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.L2AndConcentration.Providers.log_pointToPlanePartitionFunction_centered_eq_normalized
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
