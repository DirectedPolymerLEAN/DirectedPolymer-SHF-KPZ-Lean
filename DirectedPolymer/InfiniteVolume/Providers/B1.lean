module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultB1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let ξ := fun η j => ω j η
  let vLimit := fun (k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    (infiniteVolumePolymerTransitionProbability p ν β hExp (ξ η) 0 k (Nat.zero_le _) x y).toReal
  let limitCount := fun (η : Ω) =>
    ∑' k : ℕ+, ∑' y, ENNReal.ofReal ((vLimit k η y)^2)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  ∀ᵐ η ∂P, limitCount η < ∞ ∧
    Tendsto (fun N : ℕ+ => (N : ℝ) * R N η) atTop (𝓝 (limitCount η).toReal)
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.B1

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
