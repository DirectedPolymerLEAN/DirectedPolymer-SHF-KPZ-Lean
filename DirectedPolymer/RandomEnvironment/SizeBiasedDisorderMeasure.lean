module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
@[expose] public section

/-- The environment measure weighted by the normalized point-to-plane partition function. -/
noncomputable def sizeBiasedDisorderMeasure {d : ℕ+} {Ω : Type u}
    [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) : Measure Ω :=
  P.withDensity (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x)

end
end DirectedPolymer
