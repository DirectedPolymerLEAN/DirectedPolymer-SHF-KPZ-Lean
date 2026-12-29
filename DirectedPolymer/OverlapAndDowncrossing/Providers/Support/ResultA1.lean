module
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.PairProcess
import Mathlib.Tactic
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs
theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let expectedCount := fun (N : ℕ+) η => (N : ℝ) * R N η
  let limit := fun η => Filter.liminf (fun N : ℕ+ => expectedCount N η) atTop
  AEMeasurable limit P ∧
    (∀ᵐ η ∂P, 0 ≤ limit η ∧
      Tendsto (fun N : ℕ+ => expectedCount N η) atTop (𝓝 (limit η)))
) := by
  intro d p ν hν β e hG hsmall Ω m P hP ω hi hl x w R X l
  obtain ⟨v,hm,hvi,hvl,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  obtain ⟨a,ha,hs⟩ := (exists_positive_collision_tilt_iff
    (normalizedDisorderWeightVariance ν β e) (referenceWalkCollisionGreenFunction p)).mpr
    ⟨hG,hsmall⟩
  let B := (1 - ((1+normalizedDisorderWeightVariance ν β e) * ENNReal.ofReal (Real.exp a)-1)
      * referenceWalkCollisionGreenFunction p)⁻¹
  let K := (ENNReal.ofReal a)⁻¹ * B
  have hb : B < ∞ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs)
  have hk : K < ∞ := ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr ha)) hb
  have hmean (n : ℕ) : (∫⁻ z, pairSum p (normalizedGibbsFactor ν β e (fun j => v j z)) x
      (fun k => k) n ∂P) ≤ K := by
    refine (lintegral_mono fun z => pair_linear_bound p x a ha n _).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne')]
    exact mul_le_mul_right (pair_exp_bound p ν β e P v hvi hvl x a ha n) _
  have hc := (pair_submartingale p ν β e P v hm hvi hvl x (fun k => k)
    (fun _ _ h => Nat.cast_le.mpr h) hk hmean).2.2.2
  have hw := (normalizedPointToPlane_second_moment_bound_and_weakDisorder
    p ν β e P v hm hvi hvl hsmall x).2.2
  have hfin := (normalizedPointToPlane_weighted_collision_exponential_moment_iSup
    p ν β e P v hvi hvl x a ha.le).1
  have hconv : ∀ᵐ z ∂P, 0 ≤ l z ∧ Tendsto (fun i => X i z) atTop (𝓝 (l z)) := by
    filter_upwards [hc, hw, he, hfin] with z hc' hw' he' hf
    obtain ⟨c,hc'⟩ := hc'
    obtain ⟨L,hL,hw'⟩ := hw'
    have hc0 : 0 ≤ c := ge_of_tendsto hc' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    have hwt := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hw'
    rw [ENNReal.toReal_ofReal hL.le] at hwt
    have ht : Tendsto (fun i => X i z) atTop (𝓝 (c / L^2)) := by
      refine ((hc'.div (hwt.pow 2) (pow_ne_zero 2 hL.ne')).comp
        tendsto_PNat_val_atTop_atTop).congr' (Eventually.of_forall fun N => ?_)
      have hfN := (hf N).2.2.1
      have hpos := ENNReal.toReal_pos (hf N).1.ne' (hf N).2.1.ne
      simp only [Function.comp_apply, Pi.div_apply, X, R, w, he', dite_eq_left hfN,
        pair_count p ν β e (fun j => v j z) x N hfN]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hpos.ne')
    have heq : l z = c / L^2 := ht.liminf_eq
    rw [heq]
    exact ⟨div_nonneg hc0 (sq_nonneg _),ht⟩
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop ?_ (hconv.mono fun _ hz => hz.2),hconv⟩
  exact fun N => aemeasurable_const.mul (fullIntegrable p ν β P ω hl x N).aemeasurable

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
