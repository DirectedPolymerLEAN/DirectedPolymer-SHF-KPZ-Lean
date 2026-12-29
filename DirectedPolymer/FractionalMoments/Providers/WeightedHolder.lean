module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range

import DirectedPolymer.FractionalMoments.Proofs.WeightedHolder

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace DirectedPolymer.Internal.FractionalMoments
public section

/-- Assembly of the exact author-approved statement from its ordinary proof helper. -/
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
) := @change_of_measure_bound

end
end DirectedPolymer.Internal.FractionalMoments
