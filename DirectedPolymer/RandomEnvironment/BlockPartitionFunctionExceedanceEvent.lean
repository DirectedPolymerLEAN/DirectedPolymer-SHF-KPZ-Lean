module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def blockPartitionFunctionExceedanceEvent {d : ℕ+}
    {Ω : Type u} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m s k : ℕ) (Λ : Finset (LatticeSite d)) (u : ℝ≥0∞) : Set Ω :=
  {η | ∃ i : Fin k, ∃ y ∈ Λ,
    u < normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      (m + i.val * s) (m + i.val * s + s) (Nat.le_add_right _ _) y}

end
end DirectedPolymer
