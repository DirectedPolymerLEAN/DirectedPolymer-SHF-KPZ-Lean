module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultC1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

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
) := by
  intro d p ν hν β e hg hs Ω mΩ P hP ω hi hl x ξ vLimit limitCount WLimit variance G
  have h := ((C1 p ν β e hg hs P ω hi hl x).1 0).2
  have hpos (k : ℕ+) : 0 < k.val := k.property
  simp only [hpos, ite_true] at h
  refine ⟨h.1.trans ?_, h.2⟩
  rw [total_point_moment_ae p ν β e P ω hi hl x hs]
  unfold variance G
  rw [div_eq_mul_inv, ENNReal.inv_pow, sq]
  ac_rfl

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
