module

public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Providers
@[expose] public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (r : ℝ) (hr : 1 ≤ r)
  (hExpR : Integrable (fun y : ℝ => Real.exp ((r * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (N : ℕ),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let M := ∫⁻ y, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp y).val) ^ r ∂ν
  M < ∞ ∧ (∫⁻ ζ, (W N ζ) ^ r ∂P) ≤ M ^ N
) := @DirectedPolymer.Internal.StoppedMoments.Proofs.B3

end
end DirectedPolymer.Internal.StoppedMoments.Providers
