module

public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Providers
@[expose] public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
  (x : LatticeSite d) (A : ℝ≥0∞),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  IsStoppingTime (disorderFiltration ω hMeas) (firstCrossingTime W A)
) := @DirectedPolymer.Internal.StoppedMoments.Proofs.B2

end
end DirectedPolymer.Internal.StoppedMoments.Providers
