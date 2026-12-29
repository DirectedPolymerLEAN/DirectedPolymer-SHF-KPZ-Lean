module

public import DirectedPolymer.NegativeMoments.Providers.Support.ResultA3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.NegativeMoments.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  ((⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞ ↔
    ∃ A : ℝ, 1 < A ∧ (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ r ∂P) < 1) ∧
  ((⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞ ↔
    Tendsto (fun A : ℝ => (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ r ∂P)) atTop (𝓝 0))
) := @DirectedPolymer.Internal.NegativeMoments.Proofs.A3

end
end DirectedPolymer.Internal.NegativeMoments.Providers
