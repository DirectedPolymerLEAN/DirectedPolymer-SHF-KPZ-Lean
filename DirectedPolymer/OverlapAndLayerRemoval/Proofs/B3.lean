module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.Compression
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.LogMixture
public import DirectedPolymer.FreeEnergy.Proofs.SpatialLaw
public import Mathlib.Probability.IdentDistribIndep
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

open FreeEnergy

theorem segment_moments {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x
    AEMeasurable W P ∧ (∫⁻ η, W η ∂P) = 1 ∧ (∀ᵐ η ∂P, 0 < W η ∧ W η < ∞) ∧
      Integrable (fun η => Real.log (W η).toReal) P := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro W
  obtain ⟨f,hm,hI,hL,_⟩ := exists_measurable_iid_version P ν ω hl hi
  have hd := IdentDistrib.pi (fun j => (hl j).trans (hL j).symm) hi hI
  have hw := hd.comp (normalized_partitionFunctions_measurable p ν β hExp
    (fun j (ξ : ℕ+ × LatticeSite d → ℝ) => ξ j) m (m+r) hmn
    (fun j _ _ => measurable_pi_apply j) x).2
  have hmean := normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P f hm hI hL m (m+r) hmn x
  have he : (∫⁻ η, W η ∂P) = 1 := hw.lintegral_eq.trans hmean.2.1
  refine ⟨hw.aemeasurable_fst,he,?_,?_⟩
  · filter_upwards [ae_lt_top' (show AEMeasurable W P from hw.aemeasurable_fst)
      (by rw [he]; exact ENNReal.one_ne_top)] with η hη
    refine ⟨?_, hη⟩
    unfold W
    rw [normalized_pointToPlane_eq]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  · apply (hw.comp (measurable_id.ennreal_toReal.log)).integrable_iff.mpr
    apply (expected_log_shift_eq p ν β hExp P f hm hI hL m r x).integrable_iff.mpr
    exact (DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
      p ν β hExp hAbs P f hL hI).2 0 r

set_option maxHeartbeats 800000 in

theorem expected_log_partitionFunction_without_time_layer_ge : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (m n : ℕ) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n),
  let hmn := hmk.le.trans hkn
  let hPrev := Nat.le_sub_one_of_lt (hmk.trans_le hkn)
  let W : ∀ l : ℕ, m ≤ l → Ω → ℝ≥0∞ := fun l h η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m l h x
  let U : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (fun j => ω j η)) k)
      m n hmn x
  (∀ᵐ η ∂P, 0 < U η ∧ U η < ∞) ∧
  Integrable (fun η => Real.log (U η).toReal) P ∧
  Integrable (fun η => Real.log (W (n - 1) hPrev η).toReal) P ∧
  (∫ η, Real.log (W (n - 1) hPrev η).toReal ∂P) ≤ ∫ η, Real.log (U η).toReal ∂P
) :=
by
  intro ν _ β hExp hAbs d Ω _ p P _ ω hi hl x m n k hmk hkn
  rcases k with ⟨_|l,hk⟩
  · exact (Nat.not_lt_zero _ hk).elim
  intro hmn hPrev W U
  have hm : m ≤ l := Nat.le_of_lt_succ hmk
  let X := fun (e : LatticeSite d) η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω (skipArrival l e j) η) m (n-1) hPrev x
  let c := ∫ η, Real.log (W (n-1) hPrev η).toReal ∂P
  have hu (η) : U η = ∑' e, p e * X e η := by
    unfold U X
    simp_rw [normalized_pointToPlane_eq]
    exact deleted_partition_mixture p _ m l n hm hkn x
  have he (e : LatticeSite d) : (∫ η, Real.log (X e η).toReal ∂P) = c := by
    have hd := IdentDistrib.pi (fun j => (hl (skipArrival l e j)).trans (hl j).symm)
      (iIndepFun.precomp (skipArrival_injective l e) hi) hi
    exact (hd.comp (normalized_partitionFunctions_measurable p ν β hExp
      (fun j (ξ : ℕ+ × LatticeSite d → ℝ) => ξ j) m (n-1) hPrev
      (fun j _ _ => measurable_pi_apply j) x).2.ennreal_toReal.log).integral_eq
  have hb := log_mixture_bound p P X U c hu fun e => by
    obtain ⟨ha,hb,hc,hd⟩ := segment_moments p ν β hExp hAbs P (fun j => ω (skipArrival l e j))
      (iIndepFun.precomp (skipArrival_injective l e) hi) (fun j => hl _) m (n-1) hPrev x
    exact ⟨ha,hb,hc,hd,he e⟩
  exact ⟨hb.1,hb.2.1,(segment_moments p ν β hExp hAbs P ω hi hl m (n-1) hPrev x).2.2.2,hb.2.2⟩

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
