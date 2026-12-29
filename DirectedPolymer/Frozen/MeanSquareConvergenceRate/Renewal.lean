-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions

import DirectedPolymer.MeanSquareConvergenceRate.Providers.Renewal

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
public section

theorem tendsto_renewalMassFunction_tail_div_gap_tail : (
∀ (q : ℕ+ → ℝ), (∀ j, 0 ≤ q j) → Summable q →
  let ρ := ∑' j : ℕ+, q j
  let Q : ℕ → ℝ := fun n => ∑' k : ℕ, q ⟨n + k + 1, Nat.succ_pos _⟩
  ρ < 1 →
  Tendsto (fun n : ℕ => Q (n + 1) / Q n) atTop (𝓝 1) →
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Q (n / 2) ≤ C * Q n) →
  ∀ m : ℕ,
    let U : ℕ → ℝ := fun k =>
      renewalMassFunction (fun _ j => q j) m (m + k) (Nat.le_add_right m k)
    Tendsto (fun n : ℕ => (∑' k : ℕ, U (n + k + 1)) / Q n)
      atTop (𝓝 ((1 - ρ) ^ 2)⁻¹)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.MeanSquareConvergenceRate.Providers.tendsto_renewalMassFunction_tail_div_gap_tail
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
