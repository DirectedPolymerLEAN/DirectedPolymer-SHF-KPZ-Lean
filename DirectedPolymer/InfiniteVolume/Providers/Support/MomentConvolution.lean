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
public import DirectedPolymer.LocalRenewal.Providers.Support.PolyPair
public import DirectedPolymer.RenewalMoments.Providers.Support.Bounds
public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.SharpSecondMoments
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open Finset LocalRenewal.Proofs RenewalMoments

lemma sum_from (m : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' n, if m ≤ n then f n else 0) = ∑' j, f (j+m) := by
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat m), ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro k
  rw [Nat.add_comm k m, sum_range_add, sum_eq_zero
    (s := range m) (fun n hn => ite_eq_right (not_le.mpr (mem_range.mp hn))), zero_add]
  exact sum_congr rfl fun j _ => by rw [ite_eq_left (Nat.le_add_right m _), Nat.add_comm]

lemma sum_positive_convolution (f g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ+, ∑ j ∈ range k.val, f j * g (k.val-j)) =
      (∑' j, f j) * ∑' k : ℕ+, g k.val := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq, ← Equiv.pnatEquivNat.symm.tsum_eq (fun k => g k.val)]
  let a (n j : ℕ) := if j < n+1 then f j * g (n+1-j) else 0
  have ha (n : ℕ) : (∑ j ∈ range (n+1), f j * g (n+1-j)) = ∑' j, a n j := by
    rw [tsum_eq_sum (s := range (n+1)) (fun j hj => ite_eq_right (mt mem_range.mpr hj))]
    exact sum_congr rfl fun j hj => (ite_eq_left (mem_range.mp hj)).symm
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one, ha]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  simp only [a, Nat.lt_succ_iff]
  rw [sum_from, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => by rw [show i+j+1-j = i+1 by omega]

lemma pair_total {d : ℕ+} (p : PMF (LatticeSite d)) {v : ℝ≥0∞} (hv : v < ∞) :
    let u := fun r => (referenceWalkCollisionProbability p r).toReal
    (∑' k : ℕ+, Poly.pair p v k.val) =
    (1+v) * ((∑' j : ℕ, ENNReal.ofReal (mass u v.toReal j)) *
      referenceWalkCollisionGreenFunction p) := by
  intro u
  have h (j : ℕ) : 0 ≤ mass u v.toReal j :=
    mass_nn (fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg le_rfl
  unfold referenceWalkCollisionGreenFunction
  rw [← sum_positive_convolution, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_toReal (Poly.pair_finite p hv k.val), Poly.pair_value p hv k.val k.property]
  dsimp only
  rw [ENNReal.ofReal_mul (add_nonneg zero_le_one ENNReal.toReal_nonneg),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hv.ne, ENNReal.ofReal_sum_of_nonneg
      (fun j _ => mul_nonneg (h j) ENNReal.toReal_nonneg)]
  exact congrArg ((1+v) * ·) (sum_congr rfl fun j _ =>
    by rw [ENNReal.ofReal_mul (h j), ENNReal.ofReal_toReal (Poly.u_finite p _)])

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
