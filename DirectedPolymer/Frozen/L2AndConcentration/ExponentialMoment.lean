-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy
public import Mathlib.Data.Finset.Lattice.Fold

import DirectedPolymer.L2AndConcentration.Providers.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem log_pointToPlanePartitionFunction_centered_exponential_moment_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let F : Ω → ℝ := fun η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x).toReal
  let X : Ω → ℝ := fun η => F η - (∫ ξ, F ξ ∂P)
  Integrable F P ∧
  ∀ a : ℝ, |a| ≤ ρ / 2 →
    Integrable (fun η => Real.exp (a * X η)) P ∧
    (∫ η, Real.exp (a * X η) ∂P) ≤ Real.exp (((n - m : ℕ) : ℝ) * C * a ^ 2)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.L2AndConcentration.Providers.log_pointToPlanePartitionFunction_centered_exponential_moment_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
