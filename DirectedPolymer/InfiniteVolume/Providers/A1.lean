module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    ∀ (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
      W m x = ∑' y : LatticeSite d,
        normalizedPointToPointPartitionFunction p ν β hExp ξ m n hmn x y * W n y
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A1

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
