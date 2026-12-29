-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC3_1. -/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import DirectedPolymer.PolynomialChaos.ChaosMonomial
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos

import DirectedPolymer.PolynomialChaos.Providers.PC3_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem hasPolynomialChaos_sum_prod_one_add : (
∀ {ι : Type uι} [DecidableEq ι] {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  {α : Type uα} (c : α → ℝ) (S : α → Finset ι)
  (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + ∫ η, (ξ i η) ^ 2 ∂P))),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then c a else 0
  let W := fun a η => c a * ∏ i ∈ S a, (1 + ξ i η)
  (∀ A : Finset ι, Summable (fun a => if A ⊆ S a then c a else 0)) ∧
  (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
  HasPolynomialChaos P ξ ψ (fun η => ∑' a, W a η) ∧
  (∫ η, ∑' a, W a η ∂P) = ∑' a, c a
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC3_1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
