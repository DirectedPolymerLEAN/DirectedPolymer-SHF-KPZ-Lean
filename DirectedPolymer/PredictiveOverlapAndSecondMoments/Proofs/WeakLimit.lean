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
public import DirectedPolymer.L2AndConcentration.Proofs.Extended
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open L2AndConcentration

theorem bound_of_ui {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hm : Martingale f ℱ P) (hui : UniformIntegrable f 1 P)
    {g : Ω → ℝ} (ht : ∀ᵐ η ∂P, Tendsto (fun k => f k η) atTop (𝓝 (g η)))
    (k : ℕ) : eLpNorm (f k) 2 P ≤ eLpNorm g 2 P := by
  have he : ℱ.limitProcess f P =ᵐ[P] g := by
    filter_upwards [hm.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui, ht]
      with η hη hη'
    exact tendsto_nhds_unique hη hη'
  rw [eLpNorm_congr_ae (hm.ae_eq_condExp_limitProcess hui k), ← eLpNorm_congr_ae he]
  exact eLpNorm_condExp_le_eLpNorm _ (by norm_num)

theorem normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (hWeak : WeakDisorder p ν β hExp P ω x)
  (hLarge : 1 ≤ normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  (∫⁻ η, (Wlim η) ^ 2 ∂P) = ⊤
) := by
  intro d Ω _ p ν _ β hExp P _ ω hi hl m x hWeak hLarge L
  let W (k : ℕ) (η : Ω) := normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  obtain ⟨v, hv, hvi, hvl, hvω⟩ :=
    FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let w := fun j η => environmentShift m 0 (fun k => v k η) j
  have hs := environmentShift_preserves_iid_law ν P v hv hvi hvl m 0
  have hw : ∀ j, Measurable (w j) := hs.1
  have hiw : iIndepFun w P := hs.2.1
  have hlw : ∀ j, IdentDistrib (w j) id P ν := hs.2.2.1
  let V (k : ℕ) (η : Ω) := normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => w j η) 0 k (Nat.zero_le _) x
  let H (η : Ω) := normalizedPointToPlanePartitionFunctionLowerLimit
    p ν β hExp (fun j => w j η) x
  have hvw (k : ℕ) : V k =ᵐ[P] W k := by
    filter_upwards [hvω] with η hη
    dsimp only [W]
    rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
    have h := (normalizedPartitionFunctions_environmentShift p ν β hExp
      (fun j => v j η) m 0 0 k (Nat.zero_le _) x 0).2
    simpa only [Nat.add_zero, zero_add] using h
  have hhl : H =ᵐ[P] L := by
    filter_upwards [hvω] with η hη
    dsimp only [L]
    rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
  obtain ⟨hHm, _, _, hta⟩ := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P w hw hiw hlw x
  have ht : ∀ᵐ η ∂P, H η ≠ ∞ ∧ Tendsto (fun k => V k η) atTop (𝓝 (H η)) := hta
  have hmart := MartingaleLimits.canonical_real_martingale p ν β hExp P w hw hiw hlw x
  have hwv : WeakDisorder p ν β hExp P v x := by
    unfold WeakDisorder at *
    filter_upwards [hvω, hWeak] with η he ht'
    rw [← show (fun j => ω j η) = (fun j => v j η) from funext he]
    exact ht'
  have hui := (disorderPhases_iff_uniformIntegrable p ν β hExp P w hw hiw hlw x).1.mp
    ((disorderPhases_environmentShift p ν β hExp P v hv hvi hvl x m 0 x).1.mpr hwv)
  have ht' : ∀ᵐ η ∂P, Tendsto (fun k => (V k η).toReal) atTop (𝓝 (H η).toReal) := by
    filter_upwards [ht] with η h
    exact (ENNReal.tendsto_toReal h.1).comp h.2
  have hlm := moment_of_finite_version (W := L) hHm.ennreal_toReal.aestronglyMeasurable
    (hhl.mono fun _ h => congrArg ENNReal.toReal h)
    (by filter_upwards [hhl, ht] with η he hn; exact he ▸ hn.1)
  by_contra hne
  apply (not_lt_of_ge hLarge)
  apply (normalizedPointToPlane_second_moment_limit_and_criterion
    p ν β hExp P ω hi hl m x).2.2.2.mp
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (lt_top_iff_ne_top.mpr hne)
  have hfin : ∀ᵐ η ∂P, V k η ≠ ∞ :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P w hw hiw hlw
      0 k (Nat.zero_le _) x).2.2
  have hk := moment_of_finite_version (W := W k) (hmart.integrable k).aestronglyMeasurable
    ((hvw k).mono fun _ h => congrArg ENNReal.toReal h)
    (by filter_upwards [hvw k, hfin] with η he hn; exact he ▸ hn)
  change (∫⁻ η, W k η ^ 2 ∂P) ≤ ∫⁻ η, L η ^ 2 ∂P
  rw [← hk, ← hlm]
  exact pow_le_pow_left₀ zero_le (bound_of_ui hmart hui ht' k) _

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
