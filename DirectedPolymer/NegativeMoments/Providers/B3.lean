module

public import DirectedPolymer.NegativeMoments.Providers.Support.ResultB3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.NegativeMoments.Providers
@[expose] public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (q : ℝ) (hq : 0 < q),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  let logW := fun n ζ => Real.log (W n ζ).toReal
  (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) < ∞ →
    (∫⁻ ζ, (⨆ n : ℕ, ENNReal.ofReal |logW n ζ|) ^ q ∂P) < ∞
) := @DirectedPolymer.Internal.NegativeMoments.Proofs.B3

end
end DirectedPolymer.Internal.NegativeMoments.Providers
