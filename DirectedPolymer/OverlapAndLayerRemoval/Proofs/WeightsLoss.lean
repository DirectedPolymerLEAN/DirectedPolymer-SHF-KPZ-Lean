module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsOmission
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Scalar
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

open PredictiveOverlapAndSecondMoments

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {π : ι → ℝ}

/-- For the comparison sum t at least one half, use the quadratic log bound.
Otherwise each sum with one term omitted is itself at most one half. -/
theorem weights_loss_bound {Y X : ι → ℝ} {z t l m ε : ℝ}
    (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hy : ∀ i, 0 < Y i) (hx : ∀ i, 0 ≤ X i) (hε : 0 ≤ ε)
    (hxy : ∀ i, X i ≤ Real.exp ε * Y i)
    (hz : HasSum (fun i => π i * Y i) z) (ht : HasSum (fun i => π i * X i) t)
    (hl : HasSum (fun i => π i * max 0 (-Real.log (Y i))) l)
    (hm : HasSum (fun i => π i * (max 0 (-Real.log (Y i)) * (t - π i * X i - 1)^2)) m) :
    0 < z ∧ -Real.log z ≤ l ∧ t - 1 - Real.log z ≤ ε + (t - 1)^2 + 4*m := by
  obtain ⟨hzp,hlog⟩ := log_lower hp hs hy hz hl
  refine ⟨hzp,hlog,?_⟩
  rcases le_total t (1/2) with h|h
  · have hlm : l ≤ 4*m := by
      refine hasSum_le (fun i => ?_) hl (hm.mul_left _)
      have hq : 1 ≤ 4 * (t - π i * X i - 1)^2 := by
        nlinarith only [h, mul_nonneg (hp i) (hx i), sq_nonneg (t - π i * X i - 1/2)]
      linarith only [mul_le_mul_of_nonneg_left hq
        (mul_nonneg (hp i) (le_max_left 0 (-Real.log (Y i))))]
    linarith only [hlm,hlog,h,hε,sq_nonneg (t-1)]
  · have htz : t ≤ Real.exp ε * z := by
      refine hasSum_le (fun i => ?_) ht (hz.mul_left _)
      rw [mul_left_comm (Real.exp ε)]
      exact mul_le_mul_of_nonneg_left (hxy i) (hp i)
    have hlogt := Real.log_le_log (show 0 < t by linarith) htz
    rw [Real.log_mul (Real.exp_pos _).ne' hzp.ne',Real.log_exp] at hlogt
    have hlow := log_one_sub (t := 1-t) (by linarith)
    rw [sub_sub_cancel] at hlow
    have hm0 : 0 ≤ m := hm.nonneg fun i => mul_nonneg (hp i)
      (mul_nonneg (le_max_left _ _) (sq_nonneg _))
    linarith only [hlogt,hlow,hm0]

/-- Integrate the two bounds on the logarithm. Both the original sum Z and
the comparison sum T have expectation one. -/
theorem weights_integrate_loss {Z T L M : Ω → ℝ} {ε B S H : ℝ}
    (hz : Integrable Z P) (hz1 : (∫ η, Z η ∂P) = 1)
    (ht : Integrable T P) (ht1 : (∫ η, T η ∂P) = 1)
    (hl : Integrable L P) (hm : Integrable M P)
    (hv : Integrable (fun η => (T η - 1)^2) P)
    (hvb : (∫ η, (T η - 1)^2 ∂P) ≤ B * S)
    (hmb : (∫ η, M η ∂P) ≤ H * (4 * B * S))
    (h : ∀ᵐ η ∂P, 0 < Z η ∧ -Real.log (Z η) ≤ L η ∧
      T η - 1 - Real.log (Z η) ≤ ε + (T η - 1)^2 + 4*M η) :
    Integrable (fun η => Real.log (Z η)) P ∧
      0 ≤ -(∫ η, Real.log (Z η) ∂P) ∧
      -(∫ η, Real.log (Z η) ∂P) ≤ ε + ((1+16*H)*B)*S := by
  have hlog : Integrable (fun η => Real.log (Z η)) P := by
    refine Integrable.mono' (hz.abs.add hl.abs) hz.aemeasurable.log.aestronglyMeasurable ?_
    filter_upwards [h] with η hη
    rw [Real.norm_eq_abs,Pi.add_apply]
    apply abs_le.mpr
    constructor
    · linarith only [abs_nonneg (Z η),le_abs_self (L η),hη.2.1]
    · linarith only [le_abs_self (Z η),abs_nonneg (L η),Real.log_le_sub_one_of_pos hη.1]
  refine ⟨hlog,?_,?_⟩
  · have hz' : Integrable (fun η => Z η - 1) P := hz.sub (integrable_const _)
    have hu := integral_mono_ae hlog hz' (h.mono fun _ hη => Real.log_le_sub_one_of_pos hη.1)
    rw [integral_sub hz (integrable_const _),hz1,integral_const,probReal_univ,one_smul] at hu
    linarith
  · have ht' : Integrable (fun η => T η - 1) P := ht.sub (integrable_const _)
    have hu : (∫ η, T η - 1 - Real.log (Z η) ∂P) ≤
        ∫ η, ε + (T η - 1)^2 + 4*M η ∂P :=
      integral_mono_ae (ht'.sub hlog)
        (((integrable_const ε).add hv).add (hm.const_mul 4)) (h.mono fun _ hη => hη.2.2)
    rw [integral_sub ht' hlog,integral_sub ht (integrable_const _),ht1,
      integral_add (show Integrable (fun η => ε + (T η - 1)^2) P from
        (integrable_const ε).add hv) (hm.const_mul 4),
      integral_add (integrable_const ε) hv,integral_const_mul,
      integral_const,integral_const,probReal_univ,one_smul,one_smul] at hu
    linarith only [hu,hvb,hmb]

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
