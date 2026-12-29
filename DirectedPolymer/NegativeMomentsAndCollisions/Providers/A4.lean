module

public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.ResultA4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Providers
@[expose] public section

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔
    ∃ r : ℝ, 0 < r ∧ r < q ∧ (⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞
) := @DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs.A4

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Providers
