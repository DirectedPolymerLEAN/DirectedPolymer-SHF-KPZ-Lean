-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC1_1. -/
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

import DirectedPolymer.PolynomialChaos.Providers.PC1_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem integral_chaosMonomial_mul : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₂ : ∀ i, MemLp (ξ i) 2 P) (h₂' : ∀ i, MemLp (ξ' i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0) (A B : Finset ι),
  MemLp (chaosMonomial ξ A) 2 P ∧ MemLp (chaosMonomial ξ' B) 2 P ∧
  (∫ η, chaosMonomial ξ A η * chaosMonomial ξ' B η ∂P) =
    if A = B then ∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P else 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC1_1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
