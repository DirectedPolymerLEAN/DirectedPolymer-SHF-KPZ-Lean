module

public import DirectedPolymer.L2AndConcentration.Proofs.Extended
import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.L2AndConcentration
public section

/-- The shift is made once for all durations, so that the whole sequence
and its lower limit agree with the same measurable representative. -/
theorem polymer_moments : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  ((⨆ k : ℕ, M k) < ⊤ ↔
  (∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
  MemLp (fun η => (Wlim η).toReal) 2 P ∧
  Tendsto (fun k : ℕ => eLpNorm
    (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)) ∧
  ((⨆ k : ℕ, M k) < ⊤ →
    (∫⁻ η, (Wlim η) ^ 2 ∂P) = (⨆ k : ℕ, M k) ∧
    ∀ k : ℕ, (∫⁻ η, ENNReal.ofReal
      (((Wlim η).toReal - (W k η).toReal) ^ 2) ∂P) + M k = (⨆ j : ℕ, M j))
) := by
  intro d Ω _ p ν _ β hExp P _ ω hi hl m x W L M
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
  apply extended_L2 W L hmart
  · intro k
    exact (hvw k).mono fun _ h => congrArg ENNReal.toReal h
  · intro k
    have hfin : ∀ᵐ η ∂P, V k η ≠ ∞ :=
      (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P w hw hiw hlw
        0 k (Nat.zero_le _) x).2.2
    filter_upwards [hvw k, hfin] with η hη hn
    exact hη ▸ hn
  · filter_upwards [hhl, ht] with η he hn
    exact he ▸ hn.1
  · exact hHm.ennreal_toReal.aestronglyMeasurable.congr
      (hhl.mono fun _ h => congrArg ENNReal.toReal h)
  · filter_upwards [hhl, ht] with η he hn
    rw [← he]
    exact (ENNReal.tendsto_toReal hn.1).comp hn.2

/-- The finite-time collision identity is enough to obtain convergence here. -/
theorem polymer_collision_bound : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hSmall : normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p < 1)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  (⨆ k : ℕ, M k) ≤ (1 - normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p)⁻¹ ∧
  (∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
  MemLp (fun η => (Wlim η).toReal) 2 P ∧
  Tendsto (fun k : ℕ => eLpNorm
    (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hi hl hs m x W L M
  obtain ⟨v, hv, hvi, hvl, hvω⟩ :=
    FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hb : (⨆ k, M k) ≤ (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹ := by
    refine iSup_le fun k => ?_
    let V := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => v j η) m (m + k) (Nat.le_add_right m k) x
    have he : M k = ∫⁻ η, V η ^ 2 ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hvω] with η hη
      dsimp only [W, V]
      rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
    exact he.le.trans ((normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
      p ν β hExp P v hv hvi hvl m (m + k) (Nat.le_add_right m k) x).le.trans
        (referenceWalk_collision_moment_le_of_variance_mul_green_lt_one p _ hs _))
  exact ⟨hb, (polymer_moments p ν β hExp P ω hi hl m x).1.mp
    (hb.trans_lt (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hs)))⟩

end
end DirectedPolymer.Internal.L2AndConcentration
