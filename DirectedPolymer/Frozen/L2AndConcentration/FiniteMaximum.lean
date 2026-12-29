-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy
public import Mathlib.Data.Finset.Lattice.Fold

import DirectedPolymer.L2AndConcentration.Providers.B4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
public section

theorem integral_max_abs_centered_log_pointToPlanePartitionFunction_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  {ι : Type v} [Fintype ι] [Nonempty ι]
  (m n : ι → ℕ) (hmn : ∀ i, m i ≤ n i) (x : ι → LatticeSite d)
  (L : ℕ) (hL : ∀ i, n i - m i ≤ L),
  let F : ι → Ω → ℝ := fun i η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      (m i) (n i) (hmn i) (x i)).toReal
  let D : Ω → ℝ := fun η => Finset.univ.sup' Finset.univ_nonempty
    (fun i => |F i η - (∫ ξ, F i ξ ∂P)|)
  (∀ i, Integrable (F i) P) ∧ Integrable D P ∧
  ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    (∫ η, D η ∂P) ≤
      Real.log (2 * (Fintype.card ι : ℝ)) / a + C * (L : ℝ) * a
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.L2AndConcentration.Providers.integral_max_abs_centered_log_pointToPlanePartitionFunction_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
