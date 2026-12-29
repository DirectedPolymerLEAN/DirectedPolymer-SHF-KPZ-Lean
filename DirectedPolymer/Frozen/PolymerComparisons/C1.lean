-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Convex order, partition functions and weak disorder. Approved 18 December 2026, C1. -/
module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

import DirectedPolymer.PolymerComparisons.Providers.C1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem condExp_convex_ratio_le : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hMeas : ∀ j, Measurable (ω j)) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
  (hint : Integrable f (normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m))),
  let W := fun n : ℕ => fun ζ => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x).toReal
  let R := fun ζ => W N ζ / W m ζ
  Integrable (f ∘ R) P ∧
    ∀ᵐ ζ ∂P, (P[f ∘ R | disorderFiltration ω hMeas m]) ζ ≤
      ∫ w, f w ∂normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolymerComparisons.Providers.C1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
