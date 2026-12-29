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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Deviation
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Moments
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

theorem normalizedPointToPlane_uniform_small_beta_and_weakDisorder : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (hG : referenceWalkCollisionGreenFunction p < ⊤)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (a : ℝ) (ha : 0 < a) (hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν)
  (ε : ℝ) (hε : 0 < ε),
  ∃ b : ℝ, 0 < b ∧ b ≤ a / 2 ∧
  ∀ β ∈ Set.Icc 0 b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p ≤ 1 / 2 ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  WeakDisorder p ν β hExp P ω x ∧
  (⨆ k : ℕ, ∫⁻ η, (W k η) ^ 2 ∂P) ≤ 2 ∧
  (⨆ k : ℕ, ∫⁻ η, ENNReal.ofReal (((W k η).toReal - 1) ^ 2) ∂P) ≤ ENNReal.ofReal ε
) := by
  intro d p hG ν _ a ha hExpA ε hε
  obtain ⟨b,hb,hba,h⟩ := small_ratio ν a ha hExpA _ hG ε hε
  refine ⟨b,hb,hba,?_⟩
  intro β hβ
  obtain ⟨hExp,hhalf,he⟩ := h β hβ
  refine ⟨hExp,hhalf,?_⟩
  intro Ω _ P _ ω hi hl m x W
  let r := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
  have hs : r < 1 := hhalf.trans_lt (by norm_num)
  have hd : (1-r)⁻¹ ≤ 2 := by
    rw [← inv_inv (2 : ℝ≥0∞), ENNReal.inv_le_inv, ← one_div]
    apply ENNReal.le_of_add_le_add_left (ne_of_lt (hs.trans ENNReal.one_lt_top))
    rw [add_tsub_cancel_of_le hs.le]
    exact (add_le_add hhalf le_rfl).trans (by rw [ENNReal.add_halves])
  refine ⟨?_, (normalizedPointToPlane_second_moment_limit_and_criterion
    p ν β hExp P ω hi hl m x).2.1.trans_le hd, ?_⟩
  · obtain ⟨v, hv, hvi, hvl, hvω⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
    have hw := (normalizedPointToPlane_second_moment_bound_and_weakDisorder
      p ν β hExp P v hv hvi hvl hs x).2.2
    unfold WeakDisorder at *
    filter_upwards [hvω,hw] with η heq hη
    rw [show (fun j => ω j η) = (fun j => v j η) from funext heq]
    exact hη
  · refine (normalizedPointToPlane_iSup_mean_square_deviation_from_one
      p ν β hExp P ω hi hl m x hs).trans_le ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul' he hd).trans (by rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)])

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
