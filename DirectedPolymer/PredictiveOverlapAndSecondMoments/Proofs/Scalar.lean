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
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

theorem scalar_upper {z l m B : ℝ} (hp : 0 < z) (hl : -Real.log z ≤ l)
    (hm : m ^ 2 ≤ B ^ 2) :
    let R := 16*(B^2+1)*(z-1)^2 + 2*(l-m)^2
    z - 1 - Real.log z ≤ R ∧ Real.log z ^ 2 ≤ R := by
  intro R
  have hu := Real.log_le_sub_one_of_pos hp
  rcases le_total z (1/2) with h|h
  · have h1 : 1 ≤ 4*(z-1)^2 := by nlinarith [sq_nonneg (z-1/2)]
    have h2 : 1 + l^2 ≤ R := by
      dsimp only [R]
      nlinarith only [hm, sq_nonneg (l-2*m), sq_nonneg B,
        mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*(B^2+1) by positivity)]
    exact ⟨by nlinarith [sq_nonneg (l-1/2)], by nlinarith⟩
  · have h3 : 4*(z-1)^2 ≤ R := by
      dsimp only [R]
      nlinarith only [sq_nonneg (l-m), sq_nonneg (z-1), mul_nonneg (sq_nonneg B) (sq_nonneg (z-1))]
    have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hv
    have hw := mul_le_mul_of_nonneg_left hv hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hw
    constructor
    · apply le_trans _ h3
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu), sq_nonneg (z-1)]
    · apply le_trans _ h3
      rcases le_total z 1 with hz|hz
      · have he : 2*(z-1) ≤ Real.log z := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (show Real.log z ≤ 0 by linarith)]
        nlinarith
      · nlinarith [Real.log_nonneg hz, sq_nonneg (z-1)]

theorem log_one_sub {t : ℝ} (ht : t ≤ 1/2) : -t - t^2 ≤ Real.log (1-t) := by
  rcases le_total t 0 with h|h
  · have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1-t by linarith))
    rw [Real.log_inv] at hu
    have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-t by linarith)
    rw [mul_sub, mul_inv_cancel₀ (by linarith : 1-t ≠ 0)] at hv
    apply le_of_mul_le_mul_left _ (show 0 < 1-t by linarith)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)]
  let f (x : ℝ) := Real.log (1-x) + x + x^2
  have d (x : ℝ) (hx : x ≤ 1/2) :
      HasDerivAt f (-1/(1-x) + 1 + 2*x) x := by
    have he := ((((hasDerivAt_id' x).const_sub 1).log (by dsimp; linarith)).add
      (hasDerivAt_id' x)).add ((hasDerivAt_id' x).pow 2)
    simpa [f] using! he
  have hm : MonotoneOn f (Set.Icc 0 (1/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -1/(1-x) + 1 + 2*x)
      (convex_Icc _ _) (fun x hx => (d x hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx).2).hasDerivWithinAt) ?_
    intro x hx
    have hh : x ∈ Set.Icc (0:ℝ) (1/2) := interior_subset hx
    have hh' : 1 / (1-x) ≤ 1+2*x := by
      rw [div_le_iff₀ (by linarith [hh.2] : 0 < 1-x)]
      nlinarith [hh.1,hh.2]
    rw [neg_div]
    linarith
  have he := hm (show (0:ℝ) ∈ Set.Icc 0 (1/2) by simp) ⟨h,ht⟩ h
  simp only [f,sub_zero,Real.log_one,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  linarith

theorem loss_lower {z t : ℝ} (hz : 0 < z) (ht : t ≤ 1/2) :
    t * (z-1) - t^2 ≤ z - 1 - Real.log z := by
  have h : 0 < 1-t := by linarith
  have hu := Real.log_le_sub_one_of_pos (mul_pos hz h)
  rw [Real.log_mul hz.ne' h.ne'] at hu
  linarith [log_one_sub ht]

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
