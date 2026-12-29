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
public import DirectedPolymer.FreeEnergy.Proofs.Expected.FinitePrefix
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Prediction
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Ratio
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open FreeEnergy

theorem prediction_eq {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ξ : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (k : ℕ)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) 0 k (Nat.zero_le _) x ≠ ∞)
    (y : LatticeSite d) :
    predictiveEndpointProbability p (gibbsFactor β ξ) 0 (k+1) (Nat.succ_pos _) x hf y =
      ∑' z, (normalizedPointToPointPartitionFunction p ν β hExp ξ 0 k (Nat.zero_le _) x z /
        normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 k (Nat.zero_le _) x).toReal *
        (p (y-z)).toReal := by
  apply tsum_congr
  intro z
  exact congrArg (fun t => t * (p (y-z)).toReal)
    (visit_as_ratio p ν β hExp ξ 0 k (Nat.zero_le _) x hf z)

theorem overlap_integrable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (x : LatticeSite d) (k : ℕ)
    (hf : ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 k (Nat.zero_le _) x ≠ ∞) :
    let I : Ω → ℝ := fun η =>
      let w := gibbsFactor β (fun j => ω j η)
      if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
        predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
      else 0
    Integrable I P := by
  intro I
  let Q := fun z η => normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) 0 k (Nat.zero_le _) x z
  let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 k (Nat.zero_le _) x
  let R := fun y η => ∑' z, (Q z η / W η).toReal * (p (y-z)).toReal
  obtain ⟨hq,hw⟩ := normalized_partitionFunctions_measurable p ν β hExp ω
    0 k (Nat.zero_le _) (fun j _ _ => hm j) x
  have hr (y) : Measurable (R y) :=
    Measurable.tsum fun z => ((hq z).div hw).ennreal_toReal.mul measurable_const
  have hI : (fun η => ∑' y, R y η ^ 2) =ᵐ[P] I ∧ ∀ᵐ η ∂P, ‖I η‖ ≤ 1 := by
    unfold Filter.EventuallyEq
    rw [← eventually_and]
    filter_upwards [hf] with η hη
    have hu := (WposFinite p ν β hExp (fun j => ω j η) 0 k (Nat.zero_le _) x).2.mp hη
    dsimp only [I]
    rw [dite_eq_left hu]
    constructor
    · apply tsum_congr
      intro y
      exact congrArg (fun t : ℝ => t^2)
        (prediction_eq p ν β hExp (fun j => ω j η) x k hu y).symm
    · obtain ⟨_,_,_,ha,hb⟩ := predictiveEndpointProbability_normalization_and_overlap_bounds
        p (gibbsFactor β (fun j => ω j η)) 0 (k+1) (Nat.succ_pos _) x hu
      rw [Real.norm_of_nonneg ha.le]
      exact hb
  exact (integrable_const (1:ℝ)).mono'
    ((Measurable.tsum (fun y => (hr y).pow_const 2)).aestronglyMeasurable.congr hI.1) hI.2

theorem log_ratio_past {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (Y : ℝ → ℝ) (hY : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val)
    (x : LatticeSite d) (k : ℕ) (ξ ζ : ℕ+ × LatticeSite d → ℝ)
    (he : ∀ j, 0 < j.1.val → j.1.val ≤ k → ξ j = ζ j)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) 0 k (Nat.zero_le _) x ≠ ∞)
    (hg : normalizedPointToPlanePartitionFunction p ν β hExp ζ 0 (k+1) (Nat.zero_le _) x ≠ ∞) :
    let W := fun (n : ℕ) (ξ : ℕ+ × LatticeSite d → ℝ) =>
      normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 n (Nat.zero_le n) x
    let π := predictiveEndpointProbability p (gibbsFactor β ξ) 0 (k+1) (Nat.succ_pos _) x hf
    Real.log (W k ζ).toReal - Real.log (W (k+1) ζ).toReal =
      -Real.log (∑' i, π i * Y (ζ (⟨k+1,Nat.succ_pos k⟩,i))) := by
  intro W π
  obtain ⟨hq,hw⟩ := normalized_partitionFunctions_congr_on p ν β hExp ξ ζ
    0 k (Nat.zero_le _) he x
  have hf' : W k ζ ≠ ∞ := by
    dsimp only [W]
    rw [← hw]
    exact (WposFinite p ν β hExp ξ 0 k (Nat.zero_le _) x).2.mpr hf
  have hprev := (WposFinite p ν β hExp ζ 0 k (Nat.zero_le _) x).2.mp hf'
  have hnext := (WposFinite p ν β hExp ζ 0 (k+1) (Nat.zero_le _) x).2.mp hg
  have hπ : π = predictiveEndpointProbability p (gibbsFactor β ζ) 0 (k+1)
      (Nat.succ_pos _) x hprev := by
    funext y
    dsimp only [π]
    rw [prediction_eq p ν β hExp ξ x k hf, prediction_eq p ν β hExp ζ x k hprev]
    simp_rw [hq,hw]
  have hratio : (∑' i, π i * Y (ζ (⟨k+1,Nat.succ_pos k⟩,i))) =
      (W (k+1) ζ).toReal / (W k ζ).toReal := by
    rw [hπ,funext hY]
    exact (normalizedPointToPlane_ratio_eq_predictive_weighted_mean p ν β hExp ζ
      0 (k+1) (Nat.succ_pos _) x hprev hnext).tsum_eq
  have hp n : 0 < W n ζ := (WposFinite p ν β hExp ζ 0 n (Nat.zero_le _) x).1
  rw [hratio, Real.log_div (ENNReal.toReal_pos (hp _).ne' hg).ne'
    (ENNReal.toReal_pos (hp _).ne' hf').ne',neg_sub]

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
