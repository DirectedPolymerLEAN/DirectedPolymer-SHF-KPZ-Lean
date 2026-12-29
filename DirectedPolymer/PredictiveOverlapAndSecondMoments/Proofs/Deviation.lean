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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Criterion
public import DirectedPolymer.L2AndConcentration.Proofs.Extended
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open L2AndConcentration

theorem deviation_add_one {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P)
    (he : (∫ η, f η ∂P) = 1) :
    (∫⁻ η, ENNReal.ofReal ((f η - 1) ^ 2) ∂P) + 1 = eLpNorm f 2 P ^ 2 := by
  have hd : Integrable (fun η => (f η - 1)^2) P := (hf.sub (memLp_const (1 : ℝ))).integrable_sq
  have hs : (∫ η, (f η - 1) ^ 2 ∂P) + 1 = ∫ η, f η ^ 2 ∂P := by
    have h : (fun η => (f η - 1)^2) = fun η => f η ^ 2 - 2 * f η + 1 := by
      ext η; ring
    have hi := (hf.integrable (by norm_num)).const_mul 2
    rw [h, integral_add (show Integrable (fun η => f η ^ 2 - 2 * f η) P from hf.integrable_sq.sub hi) (integrable_const _),
      integral_sub hf.integrable_sq hi, integral_const_mul, he, integral_const]
    simp
    ring
  rw [square_eLpNorm_integral hf, ← hs, ENNReal.ofReal_add
    (integral_nonneg fun η => sq_nonneg _) zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun η => sq_nonneg _),
    ENNReal.ofReal_one]

theorem normalizedPointToPlane_iSup_mean_square_deviation_from_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let r := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
  (⨆ k : ℕ, ∫⁻ η, ENNReal.ofReal (((W k η).toReal - 1) ^ 2) ∂P) = r / (1 - r)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hi hl m x hSmall W r
  obtain ⟨v, hv, hvi, hvl, hvω⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hLp := (normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one
    p ν β hExp P ω hi hl m x).mpr hSmall |>.1
  have hsharp := normalizedPointToPlane_second_moment_limit_and_criterion p ν β hExp P ω hi hl m x
  have h : (⨆ k, ∫⁻ η, ENNReal.ofReal (((W k η).toReal - 1)^2) ∂P) + 1 =
      ⨆ k, ∫⁻ η, W k η ^ 2 ∂P := by
    rw [ENNReal.iSup_add]
    apply iSup_congr
    intro k
    let V (η : Ω) := normalizedPointToPlanePartitionFunction
      p ν β hExp (fun j => v j η) m (m+k) (Nat.le_add_right _ _) x
    have hw : W k =ᵐ[P] V := by
      filter_upwards [hvω] with η hη
      dsimp only [W,V]
      rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
    obtain ⟨hm, h1, hf⟩ := normalizedPointToPlanePartitionFunction_first_moment
      p ν β hExp P v hv hvi hvl m (m+k) (Nat.le_add_right _ _) x
    have he : (∫ η, (W k η).toReal ∂P) = 1 := by
      rw [integral_congr_ae (show (fun η => (W k η).toReal) =ᵐ[P] fun η => (V η).toReal
        from hw.mono fun _ h => congrArg ENNReal.toReal h),
        integral_toReal (f := V) hm.aemeasurable (hf.mono fun _ h => lt_top_iff_ne_top.mpr h)]
      exact congrArg ENNReal.toReal h1 |>.trans ENNReal.toReal_one
    refine (deviation_add_one (hLp k) he).trans
      (moment_of_finite_version (hLp k).aestronglyMeasurable EventuallyEq.rfl ?_)
    filter_upwards [hw,hf] with η heq hfin
    rw [heq]; exact hfin
  apply (ENNReal.add_left_inj ENNReal.one_ne_top).mp
  have hd : 1 - r ≠ ∞ := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have hdiv := ENNReal.div_self (tsub_pos_of_lt (show r < 1 from hSmall)).ne' hd
  calc
    _ = (1-r)⁻¹ := h.trans hsharp.2.1
    _ = (r + (1-r)) / (1-r) := by
      rw [add_tsub_cancel_of_le (show r ≤ 1 from hSmall.le), one_div]
    _ = _ := by rw [ENNReal.add_div,hdiv]

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
