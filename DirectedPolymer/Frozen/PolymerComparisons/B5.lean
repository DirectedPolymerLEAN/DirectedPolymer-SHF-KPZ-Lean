-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Convex order, partition functions and weak disorder. Approved 18 December 2026, B5. -/
module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

import DirectedPolymer.PolymerComparisons.Providers.B5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem disorderPhases_of_convexOrder : (
∀ {d₁ d₂ : ℕ+} (p₁ : PMF (LatticeSite d₁)) (p₂ : PMF (LatticeSite d₂))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ∀ N : ℕ, ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p₁ ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p₂ ν₂ β₂ hExp₂ N))
  {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
  (ω₁ : (ℕ+ × LatticeSite d₁) → Ω₁ → ℝ)
  (hIndep₁ : iIndepFun ω₁ P₁) (hLaw₁ : ∀ j, IdentDistrib (ω₁ j) id P₁ ν₁)
  (x₁ : LatticeSite d₁)
  {Ω₂ : Type v} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
  (ω₂ : (ℕ+ × LatticeSite d₂) → Ω₂ → ℝ)
  (hIndep₂ : iIndepFun ω₂ P₂) (hLaw₂ : ∀ j, IdentDistrib (ω₂ j) id P₂ ν₂)
  (x₂ : LatticeSite d₂),
  (WeakDisorder p₂ ν₂ β₂ hExp₂ P₂ ω₂ x₂ → WeakDisorder p₁ ν₁ β₁ hExp₁ P₁ ω₁ x₁) ∧
  (StrongDisorder p₁ ν₁ β₁ hExp₁ P₁ ω₁ x₁ → StrongDisorder p₂ ν₂ β₂ hExp₂ P₂ ω₂ x₂)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerComparisons.Providers.B5
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
