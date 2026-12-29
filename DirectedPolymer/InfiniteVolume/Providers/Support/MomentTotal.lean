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
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentConvolution
import Mathlib.Tactic
public import DirectedPolymer.Frozen.RenewalMoments.M5_2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open RenewalMoments LocalRenewal.Proofs

lemma total_point_moment {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (hs : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1) :
    (∑' k : ℕ+, ∑' y, ∫⁻ η,
      (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
        0 k.val (Nat.zero_le _) x y)^2 ∂P) =
      (1 + normalizedDisorderWeightVariance ν β e) *
        ((1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹ * referenceWalkCollisionGreenFunction p) := by
  let v := normalizedDisorderWeightVariance ν β e
  let u := fun r => (referenceWalkCollisionProbability p r).toReal
  have hv : v < ∞ := by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    have h : v * referenceWalkCollisionGreenFunction p < 1 := hs
    rw [he, ENNReal.top_mul (ReferenceWalkEstimates.collisionGreen_pos p).ne'] at h
    exact h.not_ge le_top
  have hm' (j : ℕ) : 0 ≤ mass u v.toReal j :=
    mass_nn (fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg le_rfl
  have hh := (normalizedPointToPlane_second_moment_limit_and_criterion
    p ν β e P ω hi hl 0 x).2.1
  have hu : (∑' j, ENNReal.ofReal (mass u v.toReal j)) = (1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹ := by
    rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1), ← hh]
    apply iSup_congr
    intro n
    have hn := (normalizedPointToPlane_second_moments_eq_renewal_sums
      p ν β e hv P ω hi hl 0 n (Nat.zero_le n) x).2.2.1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hm' j)]
    simpa only [zero_add, mass, v, u] using hn.symm
  simp_rw [Poly.total_pair p ν β e P ω hm hi hl 0 _ _ x, Nat.sub_zero]
  exact (pair_total p hv).trans (by rw [hu])

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
