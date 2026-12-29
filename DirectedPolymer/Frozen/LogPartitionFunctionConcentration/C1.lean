-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeight
public import Mathlib.Data.Finset.Lattice.Fold

import DirectedPolymer.LogPartitionFunctionConcentration.Providers.C1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  let A : ℝ := ∫ r, (Y r) ^ (-ρ) ∂ν
  Integrable (fun r => (Y r) ^ (-ρ)) ν ∧ 1 ≤ A ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let F : Ω → ℝ := fun η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x).toReal
  let X : Ω → ℝ := fun η => F η - (∫ ξ, F ξ ∂P)
  Integrable F P ∧
  ∀ u : ℝ, |u| ≤ ρ →
    Integrable (fun η => Real.exp (u * X η)) P ∧
    (∫ η, Real.exp (u * X η) ∂P) ≤
      Real.exp (((n - m : ℕ) : ℝ) * (A - 1) * (u / ρ) ^ 2)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LogPartitionFunctionConcentration.Providers.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
