module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
    ∀ (m : ℕ) (y : LatticeSite d),
      0 < W m y ∧ W m y < ∞ ∧
      (∀ (n : ℕ) (hmn : m ≤ n), (∑' z, transition m n hmn y z) = 1) ∧
      (∀ z, transition m m le_rfl y z = if z = y then 1 else 0) ∧
      (∀ z, transition m (m+1) (Nat.le_succ m) y z =
        p (z - y) *
        ENNReal.ofReal (normalizedGibbsFactor ν β hExp ξ (⟨m+1, Nat.succ_pos m⟩, z)).val *
        W (m+1) z / W m y)
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A2

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
