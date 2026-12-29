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
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentContinuation
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentTotal
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open DisorderPhases

lemma infinite_time_moment {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (hs : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1) (k : ℕ) :
    let Y (η : Ω) := (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => ω i η) x) ^ 2 *
      ∑' y, ENNReal.ofReal ((infiniteVolumePolymerTransitionProbability p ν β e
        (fun i => ω i η) 0 k (Nat.zero_le _) x y).toReal ^ 2)
    AEMeasurable Y P ∧ (∫⁻ η, Y η ∂P) = (∑' y, ∫⁻ η,
        (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
          0 k (Nat.zero_le _) x y)^2 ∂P) *
      (1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹ := by
  intro Y
  let F (r : ℕ+ × LatticeSite d → ℝ) :=
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e r x)^2
  have hF : Measurable F := (lowerLimit_measurable_field p ν β e x).pow_const _
  let H (η : Ω) := ∑' y,
    normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
      0 k (Nat.zero_le _) x y ^ 2 * F (environmentShift k (y-x) (fun i => ω i η))
  have hweak := (normalizedPointToPlane_second_moment_bound_and_weakDisorder
    p ν β e P ω hm hi hl hs x).2.2
  have hY : Y =ᵐ[P] H := by
    filter_upwards [A2 p ν β e P ω hi hl x hweak] with η hh
    let r := fun i => ω i η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β e r 0 x
    let T := infiniteVolumePolymerTransitionProbability p ν β e r 0 k (Nat.zero_le _) x
    have hz : normalizedPointToPlanePartitionFunctionLowerLimit p ν β e r x = W := by
      unfold W normalizedPointToPlanePartitionFunctionLowerLimitFrom
      rw [(environmentShift_zero_and_comp _).1]
    change (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e r x)^2 *
      (∑' y, ENNReal.ofReal ((T y).toReal^2)) = _
    rw [hz, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    have ht : T y ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum (f := T) y).trans_eq ((hh 0 x).2.2.1 k (Nat.zero_le _)))
    have hv := lowerLimit_spatial_shift p ν β e (environmentShift k 0 r) (y-x) x
    rw [(environmentShift_zero_and_comp r).2, Nat.zero_add, add_zero, sub_add_cancel] at hv
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht, ← mul_pow]
    unfold T infiniteVolumePolymerTransitionProbability
    rw [ENNReal.mul_div_cancel (hh 0 x).1.ne' (hh 0 x).2.1.ne, mul_pow]
    simp only [F, r, normalizedPointToPlanePartitionFunctionLowerLimitFrom, hv]
  have hH := squareContinuation p ν β e P ω hm hi hl x k F hF
  have hL : (∫⁻ η, F (fun i => ω i η) ∂P) = (1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹ := by
    have h := normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one
      p ν β e P ω hi hl 0 x hs
    simpa only [F, fun r => (environmentShift_zero_and_comp (d := d) r).1] using h
  refine ⟨hH.1.aemeasurable.congr hY.symm, ?_⟩
  rw [lintegral_congr_ae hY]
  exact hH.2.trans (congrArg (_ * ·) hL)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
