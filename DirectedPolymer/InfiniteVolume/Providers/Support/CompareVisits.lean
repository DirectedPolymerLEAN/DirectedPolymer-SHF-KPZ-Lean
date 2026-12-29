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

lemma compare_squares {E : Type} (p q : E → ℝ)
    (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) (hq : ∀ z, 0 ≤ q z ∧ q z ≤ 1) :
    (∑' z, ENNReal.ofReal ((p z)^2)) ≤ (∑' z, ENNReal.ofReal ((q z)^2)) +
      2 * (∑' z, ENNReal.ofReal |p z - q z|) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have he : p z ^ 2 ≤ q z ^ 2 + 2 * |p z - q z| := by
    have ha := mul_le_mul_of_nonneg_right (le_abs_self (p z - q z))
      (add_nonneg (hp z).1 (hq z).1)
    have hb := mul_le_mul_of_nonneg_left (add_le_add (hp z).2 (hq z).2)
      (abs_nonneg (p z - q z))
    nlinarith
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma visit_difference {E : Type} (p q : E → ℝ)
    (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) (hq : ∀ z, 0 ≤ q z ∧ q z ≤ 1) :
    (∑' z, ENNReal.ofReal ((p z - q z)^2)) ≤ (∑' z, ENNReal.ofReal |p z - q z|) ∧
    (∑' z, ENNReal.ofReal ((p z - q z)^2)) ≤
      (∑' z, ENNReal.ofReal ((p z)^2)) + (∑' z, ENNReal.ofReal ((q z)^2)) := by
  constructor
  · refine ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal ?_
    have h : |p z - q z| ≤ 1 := abs_le.mpr ⟨by linarith [(hp z).1, (hq z).2],
      by linarith [(hp z).2, (hq z).1]⟩
    nlinarith [sq_abs (p z - q z), abs_nonneg (p z - q z)]
  · rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (hp z).1 (hq z).1])

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
