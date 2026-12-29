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
public import DirectedPolymer.InfiniteVolume.Providers.Support.WeightedVariation
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA4
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA5
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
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

lemma comparePrefixes {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (n k : ℕ)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) 0 (n+k) (Nat.zero_le _) x ≠ ∞)
    (hprob : (∑' a, infiniteVolumePolymerPrefixProbability p ν β hExp ξ 0 n (Nat.zero_le _) x a) = 1)
    (hpos : 0 < normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ 0 x)
    (hfin : normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ 0 x < ∞)
    (hprefix : normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 n (Nat.zero_le _) x ≠ ∞) :
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    W 0 x * (∑' a, ENNReal.ofReal |(polymerPrefixProbability p (gibbsFactor β ξ) 0 n (n+k)
      (Nat.zero_le _) (Nat.le_add_right _ _) x hf a).toReal -
      (infiniteVolumePolymerPrefixProbability p ν β hExp ξ 0 n (Nat.zero_le _) x a).toReal|) ≤
      2 * ∑' y, normalizedPointToPointPartitionFunction p ν β hExp ξ 0 n (Nat.zero_le _) x y *
        ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β hExp ξ n (n+k)
          (Nat.le_add_right _ _) y).toReal - (W n y).toReal| := by
  intro W
  let w := normalizedGibbsFactor ν β hExp ξ
  let U := normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 (n+k) (Nat.zero_le _) x
  let V := fun y => normalizedPointToPlanePartitionFunction p ν β hExp ξ n (n+k)
    (Nat.le_add_right _ _) y
  let D := fun y => ENNReal.ofReal |(V y).toReal - (W n y).toReal|
  let μ : PMF (PathIncrements d (n-0)) :=
    (polymerMeasure p (gibbsFactor β ξ) 0 (n+k) (Nat.zero_le _) x hf).map
      (fun b => fun i => b (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n k) 0) i))
  let ρ : PMF (PathIncrements d (n-0)) :=
    ⟨infiniteVolumePolymerPrefixProbability p ν β hExp ξ 0 n (Nat.zero_le _) x,
      hprob ▸ ENNReal.summable.hasSum⟩
  have hu := WposFinite p ν β hExp ξ 0 (n+k) (Nat.zero_le _) x
  refine (weightedVariation μ ρ U (W 0 x) hfin.ne).trans_eq ?_
  congr 1
  simp_rw [normalized_pointToPoint_eq]
  rw [← terminalSum p w 0 n (Nat.zero_le _) x D]
  apply tsum_congr
  intro a
  let y := pathPosition 0 n x a ⟨n, Nat.zero_le _, le_rfl⟩
  let b := unnormalizedPolymerWeight p w 0 n (Nat.zero_le _) x a
  have hb : b ≠ ∞ := by
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum] at hprefix
    exact ne_top_of_le_ne_top hprefix (ENNReal.le_tsum (f := unnormalizedPolymerWeight p w 0 n (Nat.zero_le _) x) a)
  have hμ : U * μ a = b * V y := by
    change U * polymerPrefixProbability p (gibbsFactor β ξ) 0 n (n+k)
      (Nat.zero_le _) (Nat.le_add_right _ _) x hf a = _
    rw [A5 p ν β hExp, mul_comm]
    exact ENNReal.div_mul_cancel hu.1.ne' (hu.2.mpr hf)
  have hρ : W 0 x * ρ a = b * W n y := by
    change W 0 x * (b * W n y / W 0 x) = _
    rw [mul_comm, ENNReal.div_mul_cancel hpos.ne' hfin.ne]
  rw [hμ, hρ, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hb]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
