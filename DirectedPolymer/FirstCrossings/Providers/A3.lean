module

public import DirectedPolymer.FirstCrossings.Providers.Support.ResultA3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u
namespace DirectedPolymer.Internal.FirstCrossings.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  (StrongDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) = 1) ∧
    (WeakDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) < 1)
) := @DirectedPolymer.Internal.FirstCrossings.Proofs.A3

end
end DirectedPolymer.Internal.FirstCrossings.Providers
