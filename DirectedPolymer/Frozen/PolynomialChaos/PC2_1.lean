-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC2_1. -/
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

import DirectedPolymer.PolynomialChaos.Providers.PC2_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem HasPolynomialChaos.restrict : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (𝒜 : Set (Finset ι)),
  ∃ Y, HasPolynomialChaos P ξ (𝒜.indicator ψ) Y ∧
    HasPolynomialChaos P ξ (𝒜ᶜ.indicator ψ) (fun η => X η - Y η) ∧
    (∫ η, Y η * (X η - Y η) ∂P) = 0 ∧
    HasSum (fun A => if A ∈ 𝒜 then 0 else (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
      (∫ η, (X η - Y η) ^ 2 ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC2_1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
