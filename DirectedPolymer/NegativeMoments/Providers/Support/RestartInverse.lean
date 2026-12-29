module
public import DirectedPolymer.NegativeMoments.Providers.Support.PastMultiplier
public import DirectedPolymer.NegativeMoments.Providers.Support.InverseConvex
public import DirectedPolymer.StoppedMoments.Providers.Support.Restart
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

lemma inverse_restart {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (r : ℝ) (hr : 0 < r)
    {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hm : ∀ j, Measurable (ω j)) (x : LatticeSite d)
    (A : ℝ≥0∞) (hA : 1 ≤ A) (k N : ℕ) (hk : k ≤ N) :
    let W := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
      (fun j => ω j z) 0 n (Nat.zero_le n) x
    let V := fun n z => (W n z)⁻¹
    let E := {z | firstCrossingTime V A z = (k : WithTop ℕ)}
    (∫⁻ z in E, V N z ^ r ∂P) ≤ (∫⁻ z in E, V k z ^ r ∂P) *
      (∫⁻ z, V (N-k) z ^ r ∂P) := by
  intro W V E
  have hw (n) := pointToPlane_first_moment p ν β e P ω hm hi hl 0 n (Nat.zero_le _) x
  have hpos (n) (z) : 0 < W n z := by
    dsimp only [W]
    rw [normalized_pointToPlane_eq]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  have hv (n) : Measurable (V n) := (hw n).1.inv
  have hf (n) (z) : V n z ≠ ∞ := ENNReal.inv_ne_top.mpr (hpos n z).ne'
  let F := disorderFiltration ω hm
  have ha : Adapted F V := fun n =>
    (partitionFunctions_measurable_past p ν β e ω hm 0 n (Nat.zero_le n) x).2.inv
  have hs : IsStoppingTime F (firstCrossingTime V A) :=
    ha.isStoppingTime_hittingAfter measurableSet_Ici
  have he : MeasurableSet[F k] E := hs.measurableSet_eq k
  by_cases hfin : (∫⁻ z, V (N-k) z ^ r ∂P) < ∞
  · let f := fun w : ℝ => w ^ (-r)
    have hmf : Measurable f := measurable_id.pow_const _
    have hlaw : normalizedPointToPlanePartitionFunctionLaw p ν β e (N-k) =
        P.map (fun z => (W (N-k) z).toReal) := by
      simpa only [Nat.sub_zero] using
        (normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean
          p ν β e P ω hi hl 0 (N-k) (Nat.zero_le _) x).1
    obtain ⟨hI,hEq⟩ := StoppedMoments.Proofs.power_identity (hv (N-k))
      (ae_of_all P (hf _)) r hr.le hfin
    have hfi : Integrable f (normalizedPointToPlanePartitionFunctionLaw p ν β e (N-k)) := by
      rw [hlaw, integrable_map_measure hmf.aestronglyMeasurable
        (hw (N-k)).1.ennreal_toReal.aemeasurable]
      simpa only [Function.comp_def,f,V, ENNReal.toReal_inv, Real.inv_rpow ENNReal.toReal_nonneg,
        Real.rpow_neg ENNReal.toReal_nonneg] using hI
    have h := condExp_convex_ratio_le p ν β e P ω hi hl hm x k N hk f (convex_inverse hr) hfi
    dsimp only at h
    rw [hlaw, integral_map (hw (N-k)).1.ennreal_toReal.aemeasurable hmf.aestronglyMeasurable] at h
    let R := fun z => f ((W N z).toReal / (W k z).toReal)
    have hR : Measurable R :=
      hmf.comp ((hw N).1.ennreal_toReal.div (hw k).1.ennreal_toReal)
    have hp (z) : 0 ≤ R z := Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
    have hmul := multiply_conditional_bound (P := P) (F.le k) hR hp h.1 _ h.2
      ((ha k).pow_const r) he
    have heq : ENNReal.ofReal (∫ z, f (W (N-k) z).toReal ∂P) =
        ∫⁻ z, V (N-k) z ^ r ∂P := by
      simpa only [V,f,Measure.restrict_univ,ENNReal.toReal_inv,Real.inv_rpow ENNReal.toReal_nonneg,
        Real.rpow_neg ENNReal.toReal_nonneg] using hEq Set.univ
    rw [← heq]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmul
    filter_upwards [ae_restrict_of_ae (hw k).2.2] with z hkf
    have hkn : (W k z).toReal ≠ 0 := (ENNReal.toReal_pos (hpos k z).ne' hkf).ne'
    have hid : (V k z).toReal ^ r * R z = (V N z).toReal ^ r := by
      dsimp only [R, f, V]
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
        inv_div, ← mul_div_assoc, inv_mul_cancel₀ hkn, one_div]
    change V N z ^ r = V k z ^ r * ENNReal.ofReal (R z)
    rw [← ENNReal.ofReal_toReal (hf N z), ← ENNReal.ofReal_toReal (hf k z),
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
      ← ENNReal.ofReal_mul (by positivity), hid]
  · by_cases hz : P E = 0
    · rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
      exact bot_le
    have hb : P E ≤ ∫⁻ z in E, V k z ^ r ∂P := by
      rw [← setLIntegral_one]
      apply setLIntegral_mono_ae ((hv k).pow_const r).aemeasurable.restrict
      refine ae_of_all P fun z hz' => ?_
      have ht := ((firstCrossingTime_and_valueAtFirstCrossing V A z).1 k).mp hz'
      exact ENNReal.one_le_rpow (hA.trans ht.2.1) hr
    rw [not_lt_top_iff.mp hfin, ENNReal.mul_top (ne_of_gt ((pos_of_ne_zero hz).trans_le hb))]
    exact le_top

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
