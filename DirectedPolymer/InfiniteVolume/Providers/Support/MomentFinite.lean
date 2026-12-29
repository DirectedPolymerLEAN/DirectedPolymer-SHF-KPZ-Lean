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
public import DirectedPolymer.InfiniteVolume.Providers.Support.VisitRatio
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open PredictiveOverlapAndSecondMoments

lemma finite_time_moment {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (k N : ℕ) (hk : k ≤ N) :
    let ξ := fun η j => ω j η
    let Y (η : Ω) := (normalizedPointToPlanePartitionFunction p ν β e (ξ η)
      0 N (Nat.zero_le _) x)^2 *
      ∑' y, ENNReal.ofReal ((if hf :
        pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k, Nat.zero_le _, hk⟩ y else 0) ^ 2)
    AEMeasurable Y P ∧ (∫⁻ η, Y η ∂P) = (∑' y, ∫⁻ η,
        (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
          0 k (Nat.zero_le _) x y)^2 ∂P) *
      (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β e (fun i => ω i η)
          0 (N-k) (Nat.zero_le _) x)^2 ∂P) := by
  intro ξ Y
  let F (r : ℕ+ × LatticeSite d → ℝ) := normalizedPointToPlanePartitionFunction
    p ν β e r 0 (N-k) (Nat.zero_le _) x ^ 2
  have hF : Measurable F := (normalized_partitionFunctions_measurable
    p ν β e (fun i => fun r : ℕ+ × LatticeSite d → ℝ => r i) 0 (N-k) (Nat.zero_le _)
    (fun i _ _ => measurable_pi_apply i) x).2.pow_const 2
  let H (η : Ω) := ∑' y,
    normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
      0 k (Nat.zero_le _) x y ^ 2 * F (environmentShift k (y-x) (fun i => ω i η))
  have hY : Y =ᵐ[P] H := by
    filter_upwards [(pointToPlane_first_moment p ν β e P ω hm hi hl 0 N
      (Nat.zero_le _) x).2.2] with η hη
    have hz := WposFinite p ν β e (ξ η) 0 N (Nat.zero_le _) x
    have hf := hz.2.mp hη
    unfold Y H
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    split
    case isFalse bad => exact (bad hf).elim
    unfold polymerVisitProbability
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ← mul_pow, visitMass p ν β e (ξ η) k N hk x hf y,
      ENNReal.mul_div_cancel hz.1.ne' hη, mul_pow]
    have he : F (environmentShift k (y-x) (ξ η)) =
        normalizedPointToPlanePartitionFunction p ν β e (ξ η) k N hk y ^ 2 := by
      have hu := (normalizedPartitionFunctions_environmentShift p ν β e
        (ξ η) k (y-x) 0 (N-k) (Nat.zero_le _) x 0).2
      simp only [Nat.add_zero, Nat.add_sub_of_le hk, sub_add_cancel] at hu
      exact congrArg (fun z : ℝ≥0∞ => z^2) hu
    exact congrArg (_ * ·) he.symm
  have hH := squareContinuation p ν β e P ω hm hi hl x k F hF
  exact ⟨hH.1.aemeasurable.congr hY.symm, (lintegral_congr_ae hY).trans hH.2⟩

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
