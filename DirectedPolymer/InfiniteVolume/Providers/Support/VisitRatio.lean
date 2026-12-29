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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Mass
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
public import DirectedPolymer.FiniteVolume.OverlapProofs.VisitPartitionRatio
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

/-- Finite visit mass, keeping the normalized continuation as a factor. -/
lemma visitMass {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (k N : ℕ) (h : k ≤ N) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) 0 N (Nat.zero_le _) x ≠ ∞)
    (z : LatticeSite d) :
    (PMF.map (fun s : PathIncrements d (N-0) =>
      pathPosition 0 N x s ⟨k, Nat.zero_le k, h⟩)
      (polymerMeasure p (gibbsFactor β ξ) 0 N (Nat.zero_le _) x hf)) z =
      normalizedPointToPointPartitionFunction p ν β hExp ξ 0 k (Nat.zero_le _) x z *
        normalizedPointToPlanePartitionFunction p ν β hExp ξ k N h z /
          normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 N (Nat.zero_le _) x := by
  rw [PMF.map_apply, normalized_pointToPoint_eq, normalized_pointToPlane_eq p ν β hExp ξ k N,
    ← GibbsOverlap.visit_weight_sum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro b
  rw [normalizedMass p ν β hExp ξ 0 N (Nat.zero_le _) x hf b, div_eq_mul_inv]
  by_cases hh : pathPosition 0 N x b ⟨k, Nat.zero_le k, h⟩ = z
  · simp only [hh, ite_true]
  · simp only [hh, Ne.symm hh, ite_false, zero_mul]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
