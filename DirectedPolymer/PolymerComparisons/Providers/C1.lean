module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultC1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem C1 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hMeas : ∀ j, Measurable (ω j)) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
  (hint : Integrable f (normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m))),
  let W := fun n : ℕ => fun ζ => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x).toReal
  let R := fun ζ => W N ζ / W m ζ
  Integrable (f ∘ R) P ∧
    ∀ᵐ ζ ∂P, (P[f ∘ R | disorderFiltration ω hMeas m]) ζ ≤
      ∫ w, f w ∂normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m)
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.C1

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
