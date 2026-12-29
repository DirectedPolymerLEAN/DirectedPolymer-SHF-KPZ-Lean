module

public import DirectedPolymer.NegativeMoments.Providers.Support.ResultB2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.NegativeMoments.Providers
@[expose] public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (u : ℝ) (hu : 0 < u),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  P {ζ | (⨅ n : ℕ, W n ζ) ≤ ENNReal.ofReal u} ≤
    (ENNReal.ofReal u) ^ r * (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P)
) := @DirectedPolymer.Internal.NegativeMoments.Proofs.B2

end
end DirectedPolymer.Internal.NegativeMoments.Providers
