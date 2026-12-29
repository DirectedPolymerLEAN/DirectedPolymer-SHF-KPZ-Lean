module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA8

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem A8 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let ξ := fun η j => ω j η
  let variation := fun (n k : ℕ) (η : Ω) =>
    if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 (n+k)
        (Nat.zero_le _) x ≠ ∞ then
      ∑' a : PathIncrements d (n - 0),
        ENNReal.ofReal |(polymerPrefixProbability p (gibbsFactor β (ξ η)) 0 n (n+k)
          (Nat.zero_le _) (Nat.le_add_right _ _) x hf a).toReal -
          (infiniteVolumePolymerPrefixProbability p ν β hExp (ξ η) 0 n
            (Nat.zero_le _) x a).toReal|
    else 0
  let W := fun (η : Ω) => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  (∀ n k : ℕ, (∫⁻ η, W η * variation n k η ∂P) ≤ 2 *
    ∫⁻ η, ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β hExp
      (ξ η) 0 k (Nat.zero_le _) x).toReal - (W η).toReal| ∂P) ∧
  Tendsto (fun k => ⨆ n, ∫⁻ η, variation n k η ∂P) atTop (𝓝 0)
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.A8

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
