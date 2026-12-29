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
public import DirectedPolymer.InfiniteVolume.Providers.Support.CountableVariation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open GibbsOverlap
/-- Change the normalization with the total mass on the limiting side.
The two factors come from the pointwise error and the error in the total mass. -/
lemma weightedVariation {α : Type*} (p q : PMF α) (a b : ℝ≥0∞) (hb : b ≠ ∞) :
    b * (∑' i, ENNReal.ofReal |(p i).toReal - (q i).toReal|) ≤
      2 * ∑' i, ENNReal.ofReal |(a * p i).toReal - (b * q i).toReal| := by
  let P := fun i => (p i).toReal
  let Q := fun i => (q i).toReal
  let e := fun i => a.toReal * P i - b.toReal * Q i
  have hp : Summable P := pmf_real_summable p
  have hq : Summable Q := pmf_real_summable q
  have he : Summable e := (hp.mul_left _).sub (hq.mul_left _)
  have hmass : |a.toReal - b.toReal| ≤ ∑' i, |e i| := by
    have hsum : (∑' i, e i) = a.toReal - b.toReal := by
      unfold e P Q
      rw [Summable.tsum_sub (hp.mul_left _) (hq.mul_left _), tsum_mul_left, tsum_mul_left,
        pmf_real_sum, pmf_real_sum, mul_one, mul_one]
    simpa only [hsum, Real.norm_eq_abs] using norm_tsum_le_tsum_norm he.norm
  have hpt (i : α) : b.toReal * |P i - Q i| ≤
      |a.toReal - b.toReal| * P i + |e i| := by
    have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
    have hp0 : 0 ≤ P i := ENNReal.toReal_nonneg
    calc
      _ = |(b.toReal - a.toReal) * P i + e i| := by
        rw [show (b.toReal - a.toReal) * P i + e i = b.toReal * (P i - Q i) by unfold e; ring,
          abs_mul, abs_of_nonneg hb0]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg hp0, abs_sub_comm]
  have hsum := Summable.tsum_le_tsum hpt ((hp.sub hq).abs.mul_left _)
    ((hp.mul_left _).add he.abs)
  rw [tsum_mul_left, Summable.tsum_add (hp.mul_left _) he.abs, tsum_mul_left,
    show ∑' i, P i = 1 from pmf_real_sum p, mul_one] at hsum
  have hreal : b.toReal * (∑' i, |P i - Q i|) ≤ 2 * ∑' i, |e i| := by
    rw [two_mul]
    exact hsum.trans (add_le_add_left hmass _)
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hp.sub hq).abs,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) he.abs] at h
  simpa only [ENNReal.toReal_mul, e, P, Q] using h

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
