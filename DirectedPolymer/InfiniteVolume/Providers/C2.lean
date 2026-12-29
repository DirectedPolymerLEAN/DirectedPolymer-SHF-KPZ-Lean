module

public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultC2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.InfiniteVolume.Providers
@[expose] public section


theorem C2 : (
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
  let WLimit := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  let variance := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  (∫⁻ η, (WLimit η)^2 * limitCount η ∂P) =
      (1 + variance) * G / (1 - variance * G)^2 ∧
  (∫⁻ η, (WLimit η)^2 * limitCount η ∂P) < ∞
) := @DirectedPolymer.Internal.InfiniteVolume.Proofs.C2

end
end DirectedPolymer.Internal.InfiniteVolume.Providers
