module

public import DirectedPolymer.Spine.Proofs.Trials

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem probability_some_target_missed_by_independent_samples : (
∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  {κ : Type w} [Fintype κ] (A : κ → Set (X × Y)) (hA : ∀ j, MeasurableSet (A j))
  (k : ℕ) (b : ℝ),
  (μ.prod (Measure.pi (fun _ : Fin k => ν))).real
    {z | ∃ j, ∀ i, (z.1, z.2 i) ∉ A j} ≤
    (∑ j, μ.real {x | ν.real {y | (x, y) ∈ A j} ≤ b}) +
      (Fintype.card κ : ℝ) * Real.exp (-(k : ℝ) * b)
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.probability_some_target_missed_by_independent_samples

end
end DirectedPolymer.Internal.Spine.Providers
