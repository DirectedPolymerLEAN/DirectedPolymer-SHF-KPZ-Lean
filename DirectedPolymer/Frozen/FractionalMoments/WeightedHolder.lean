-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Providers.WeightedHolder

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer
public section

theorem integrable_rpow_and_integral_rpow_le_change_of_measure : (
∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X g : Ω → ℝ) (γ : ℝ),
  0 < γ → γ < 1 →
  (∀ᵐ η ∂P, 0 ≤ X η) → (∀ᵐ η ∂P, 0 < g η) →
  Integrable (fun η => Real.rpow (g η) (-γ / (1 - γ))) P →
  Integrable (fun η => g η * X η) P →
  Integrable (fun η => Real.rpow (X η) γ) P ∧
  (∫ η, Real.rpow (X η) γ ∂P) ≤
    Real.rpow (∫ η, Real.rpow (g η) (-γ / (1 - γ)) ∂P) (1 - γ) *
      Real.rpow (∫ η, g η * X η ∂P) γ
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FractionalMoments.integrable_rpow_and_integral_rpow_le_change_of_measure
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
