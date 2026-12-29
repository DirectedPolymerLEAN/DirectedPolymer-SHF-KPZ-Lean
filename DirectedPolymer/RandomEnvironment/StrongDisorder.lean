module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
@[expose] public section

/-- Strong disorder means almost-sure convergence to zero. -/
def StrongDisorder {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (x : LatticeSite d) : Prop :=
  ∀ᵐ η ∂P, Tendsto
    (fun n : ℕ => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x) atTop (𝓝 (0 : ℝ≥0∞))

end
end DirectedPolymer
