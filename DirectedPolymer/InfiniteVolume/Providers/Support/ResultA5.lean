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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Restriction
public import DirectedPolymer.InfiniteVolume.Providers.Support.Mass
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (ξ : ℕ+ × LatticeSite d → ℝ)
  (m n N : ℕ) (hmn : m ≤ n) (hnN : n ≤ N) (x : LatticeSite d)
  (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) m N (hmn.trans hnN) x ≠ ∞)
  (a : PathIncrements d (n - m)),
  polymerPrefixProbability p (gibbsFactor β ξ) m n N hmn hnN x hf a =
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ξ) m n hmn x a *
      normalizedPointToPlanePartitionFunction p ν β hExp ξ n N hnN
        (pathPosition m n x a ⟨n, hmn, le_rfl⟩) /
      normalizedPointToPlanePartitionFunction p ν β hExp ξ m N (hmn.trans hnN) x
) := by
  intro d p ν hν β hExp ξ m n N hmn hnN x hf a
  have split := restrictionSum p (normalizedGibbsFactor ν β hExp ξ) m n N hmn hnN x
    (fun _ => 1) a
  simp only [mul_one] at split
  rw [polymerPrefixProbability, PMF.map_apply,
    normalized_pointToPlane_eq p ν β hExp ξ n N, pointToPlanePartitionFunction,
    ← split, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro b
  rw [normalizedMass p ν β hExp ξ m N (hmn.trans hnN) x hf b, div_eq_mul_inv]
  by_cases h : (fun i => b (Fin.castLE (Nat.sub_le_sub_right hnN m) i)) = a
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false, zero_mul]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
