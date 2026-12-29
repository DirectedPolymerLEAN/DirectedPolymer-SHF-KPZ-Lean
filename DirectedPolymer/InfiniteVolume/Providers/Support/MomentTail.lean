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
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma vanishing_moment_tail (a : ℕ → ℝ≥0∞) (ha : (∑' k : ℕ+, a k.val) < ∞) :
    Tendsto (fun m : ℕ => ∑' k : ℕ+, if m < k.val then a k.val else 0) atTop (𝓝 0) := by
  let f (j : ℕ) := a (j+1)
  have hf : (∑' j, f j) ≠ ∞ :=
    ((Equiv.pnatEquivNat.symm.tsum_eq (fun k : ℕ+ => a k.val))).trans_ne ha.ne
  refine (ENNReal.tendsto_sum_nat_add f hf).congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [← Equiv.pnatEquivNat.symm.tsum_eq, ← sum_from m f]
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.lt_succ_iff, f]

lemma finite_total_moment (a : ℕ → ℝ≥0∞) (G v : ℝ≥0∞) (hg : G < ∞)
    (hp : 0 < G) (hs : v * G < 1)
    (ha : (∑' k : ℕ+, a k.val) = (1+v) * ((1 - v * G)⁻¹ * G)) :
    (1-v*G)⁻¹ < ∞ ∧ (∑' k : ℕ+, a k.val) < ∞ := by
  have hv : v < ∞ := by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    rw [he, ENNReal.top_mul hp.ne'] at hs
    exact hs.not_ge le_top
  have hL := lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hs).ne')
  rw [ha]
  exact ⟨hL, ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hv⟩)
    (ENNReal.mul_lt_top hL hg)⟩

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
