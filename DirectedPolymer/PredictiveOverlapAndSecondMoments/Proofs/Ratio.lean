module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Prediction
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open DisorderPhases

theorem visit_as_ratio {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m k : ℕ) (h : m ≤ k) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ω) m k h x ≠ ∞) (z : LatticeSite d) :
    polymerVisitProbability p (gibbsFactor β ω) m k h x hf ⟨k,h,le_rfl⟩ z =
      (normalizedPointToPointPartitionFunction p ν β hExp ω m k h x z /
        normalizedPointToPlanePartitionFunction p ν β hExp ω m k h x).toReal := by
  rw [polymerVisitProbability_eq_partition_function_ratio p _ m k h x hf k h le_rfl z, pointToPlanePartitionFunction_zero_duration,
    mul_one, normalizedPointToPlane_eq_scalar, normalizedPointToPointPartitionFunction,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]

theorem WposFinite {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m k : ℕ) (h : m ≤ k) (x : LatticeSite d) :
    let W := normalizedPointToPlanePartitionFunction p ν β hExp ω m k h x
    0 < W ∧ (W ≠ ∞ ↔ pointToPlanePartitionFunction p (gibbsFactor β ω) m k h x ≠ ∞) := by
  dsimp only
  rw [normalizedPointToPlane_eq_scalar]
  have hp := ENNReal.ofReal_pos.mpr (Real.exp_pos (-((k - m : ℕ) : ℝ) * cgf id ν β))
  exact ⟨ENNReal.mul_pos_iff.mpr ⟨hp, pointToPlanePartitionFunction_pos _ _ _ _ _ _⟩,
    fun hW htop => hW (by rw [htop, ENNReal.mul_top hp.ne']),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top⟩

theorem predictiveSum {d : ℕ+} (p : PMF (LatticeSite d))
    (b : LatticeSite d → ℝ≥0∞) (w : LatticeSite d → ℝ) (hw : ∀ y, 0 < w y)
    (c : ℝ≥0∞) (h : (∑' z, b z * (∑' y, p (y-z) * ENNReal.ofReal (w y))) = c)
    (hb : ∀ z, b z ≠ ∞) (hc : c ≠ ∞) :
    HasSum (fun y => (∑' z, (b z).toReal * (p (y-z)).toReal) * w y) c.toReal := by
  let f (y : LatticeSite d) := (∑' z, b z * p (y-z)) * ENNReal.ofReal (w y)
  have ht : (∑' y, f y) = c := by
    dsimp only [f]
    simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    exact h
  have hfin : ∀ y, f y ≠ ∞ := fun y =>
    ne_top_of_le_ne_top (show (∑' y, f y) ≠ ∞ by rw [ht]; exact hc) (ENNReal.le_tsum (f := f) y)
  have hf (y) : (f y).toReal = (∑' z, (b z).toReal * (p (y-z)).toReal) * w y := by
    dsimp only [f]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw y).le,
      ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top (hb z) (p.apply_ne_top _))]
    simp only [ENNReal.toReal_mul]
  simp_rw [← hf]
  apply (ENNReal.summable_toReal (show ∑' y, f y ≠ ∞ by rw [ht]; exact hc)).hasSum_iff.mpr
  exact (ENNReal.tsum_toReal_eq hfin).symm.trans (congrArg ENNReal.toReal ht)

theorem normalizedPointToPlane_ratio_eq_predictive_weighted_mean : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
  (hPrev : pointToPlanePartitionFunction p (gibbsFactor β ω) m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x ≠ ∞)
  (hNext : pointToPlanePartitionFunction p (gibbsFactor β ω) m n hmn.le x ≠ ∞),
  let π := predictiveEndpointProbability p (gibbsFactor β ω) m n hmn x hPrev
  let W := normalizedPointToPlanePartitionFunction p ν β hExp ω
  HasSum (fun y => π y * (normalizedDisorderWeight ν β hExp
    (ω (⟨n, Nat.zero_lt_of_lt hmn⟩, y))).val)
    ((W m n hmn.le x).toReal /
      (W m (n - 1) (Nat.le_sub_one_of_lt hmn) x).toReal)
) := by
  intro d p ν _ β hExp ω m n hmn x hPrev hNext
  obtain _ | k := n
  · exact (Nat.not_lt_zero _ hmn).elim
  let h : m ≤ k := Nat.le_of_lt_succ hmn
  let W := normalizedPointToPlanePartitionFunction p ν β hExp ω
  let Q := normalizedPointToPointPartitionFunction p ν β hExp ω m k h x
  let Y (y : LatticeSite d) := (normalizedDisorderWeight ν β hExp (ω (⟨k+1, Nat.succ_pos k⟩,y))).val
  have hp : W m k h x ≠ 0 := (WposFinite p ν β hExp ω m k h x).1.ne'
  have hf : W m k h x ≠ ∞ := (WposFinite p ν β hExp ω m k h x).2.mpr hPrev
  have hg : W m (k+1) hmn.le x ≠ ∞ := (WposFinite p ν β hExp ω m (k+1) hmn.le x).2.mpr hNext
  have hh : (∑' z, Q z / W m k h x * (∑' y, p (y-z) * ENNReal.ofReal (Y y))) =
      W m (k+1) hmn.le x / W m k h x := by
    have cut := normalized_concatenation p ν β hExp ω m k (k+1) h (Nat.le_succ k) x
    change W m (k+1) hmn.le x = _ at cut
    rw [cut, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro z
    rw [normalized_pointToPlane_eq, singleStepPlane, div_eq_mul_inv, mul_right_comm]
    rfl
  have hs := predictiveSum p (fun z => Q z / W m k h x) Y
    (fun _ => (normalizedDisorderWeight _ _ _ _).property) _ hh
    (fun z => ENNReal.div_ne_top (ne_top_of_le_ne_top hf (ENNReal.le_tsum (f := Q) z)) hp)
    (ENNReal.div_ne_top hg hp)
  rw [ENNReal.toReal_div] at hs
  have eqπ (y) : predictiveEndpointProbability p (gibbsFactor β ω) m (k+1) hmn x hPrev y =
      ∑' z, (Q z / W m k h x).toReal * (p (y-z)).toReal := by
    apply tsum_congr
    intro z
    exact congrArg (fun a => a * (p (y-z)).toReal) (visit_as_ratio p ν β hExp ω m k h x hPrev z)
  dsimp only
  simp_rw [eqπ]
  exact hs

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
