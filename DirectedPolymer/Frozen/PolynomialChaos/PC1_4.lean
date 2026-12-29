-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC1_4. -/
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

import DirectedPolymer.PolynomialChaos.Providers.PC1_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem HasPolynomialChaos.integral_mul : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (φ : Finset ι → ℝ) (Y : Ω → ℝ) (hY : HasPolynomialChaos P ξ' φ Y),
  let w := fun A => ψ A * φ A * (∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P)
  HasSum w (∫ η, X η * Y η ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (cov[X, Y; P])
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC1_4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
