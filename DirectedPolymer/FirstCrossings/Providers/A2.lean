module

public import DirectedPolymer.FirstCrossings.Providers.Support.ResultA2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u
namespace DirectedPolymer.Internal.FirstCrossings.Providers
@[expose] public section

theorem A2 : (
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
  let τ := firstCrossingTime W (ENNReal.ofReal A)
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  (∫⁻ ζ, H ζ ∂P) + (∫⁻ ζ in {η | τ η = ⊤}, Wlim ζ ∂P) = 1 ∧
    P {ζ | τ ζ < ⊤} ≤ 1 / ENNReal.ofReal A
) := @DirectedPolymer.Internal.FirstCrossings.Proofs.A2

end
end DirectedPolymer.Internal.FirstCrossings.Providers
