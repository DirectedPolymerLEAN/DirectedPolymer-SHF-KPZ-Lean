module
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.Identify
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

variable {d : ℕ+} {Ω : Type u} [m : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun r : ℝ => Real.exp (β*r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (f : ℕ → ℝ≥0∞)

include hi hl in
theorem pair_submartingale (hf : Monotone f) {K : ℝ≥0∞} (hK : K < ∞)
    (hb : ∀ n, (∫⁻ z, pairSum p (normalizedGibbsFactor ν β e (fun q => ω q z)) x f n ∂P) ≤ K) :
    let H := fun k z => (pairSum p (normalizedGibbsFactor ν β e (fun q => ω q z)) x f k).toReal
    Submartingale H (disorderFiltration ω hm) P ∧ 0 ≤ H ∧
      (∀ n, (∫ z, H n z ∂P) ≤ K.toReal) ∧
      ∀ᵐ z ∂P, ∃ l : ℝ, Tendsto (fun n => H n z) atTop (𝓝 l) := by
  intro H
  let V := fun k z => pairSum p (normalizedGibbsFactor ν β e (fun q => ω q z)) x f k
  have hv (n) : AEMeasurable (V n) P :=
    ((pair_past p ν β e ω hm x f n).mono ((disorderFiltration ω hm).le n) le_rfl).aemeasurable
  have hfin (n) : ∀ᵐ z ∂P, V n z < ∞ := ae_lt_top' (hv n) ((hb n).trans_lt hK).ne
  have hint (n) : Integrable (H n) P := integrable_toReal_of_lintegral_ne_top (hv n)
    ((hb n).trans_lt hK).ne
  have hsub : Submartingale H (disorderFiltration ω hm) P := by
    refine submartingale_of_setIntegral_le_succ
      (fun n => (pair_past p ν β e ω hm x f n).ennreal_toReal.stronglyMeasurable) hint ?_
    intro n A hA
    change (∫ z in A, (V n z).toReal ∂P) ≤ (∫ z in A, (V (n+1) z).toReal ∂P)
    rw [integral_toReal (hv n).restrict (ae_restrict_of_ae (hfin n)),
      integral_toReal (hv _).restrict (ae_restrict_of_ae (hfin _))]
    exact ENNReal.toReal_mono ((setLIntegral_le_lintegral _ _).trans_lt
      ((hb _).trans_lt hK)).ne (pair_growth p ν β e P ω hm hi hl x f hf n A hA)
  refine ⟨hsub,fun _ _ => ENNReal.toReal_nonneg,?_,?_⟩
  · intro n
    change (∫ z, (V n z).toReal ∂P) ≤ _
    rw [integral_toReal (hv n) (hfin n)]
    exact ENNReal.toReal_mono hK.ne (hb n)
  · refine hsub.exists_ae_tendsto_of_bdd (R := K.toNNReal) ?_
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm (hint n).aestronglyMeasurable, ENNReal.coe_toNNReal hK.ne]
    refine le_trans (lintegral_mono fun z => ?_) (hb n)
    change ‖(V n z).toReal‖ₑ ≤ V n z
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le

include hi hl in
theorem pair_exp_bound (a : ℝ) (ha : 0 < a) :
    let K := (1 - ((1+normalizedDisorderWeightVariance ν β e) * ENNReal.ofReal (Real.exp a)-1)
      * referenceWalkCollisionGreenFunction p)⁻¹
    ∀ n, (∫⁻ z, pairSum p (normalizedGibbsFactor ν β e (fun j => ω j z)) x
      (fun k => ENNReal.ofReal (Real.exp (a * k))) n ∂P) ≤ K := by
  intro K n
  obtain ⟨h,_,_,_,he⟩ :=
    normalizedPointToPlane_weighted_collision_exponential_moment_iSup p ν β e P ω hi hl x a ha.le
  refine le_trans (le_of_eq ?_) ((le_iSup _ n).trans_eq he)
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  have hf := (hz n).2.2.1
  rw [pair_normalize p ν β e _ x _ n hf, dite_eq_left hf]

theorem pair_linear_bound (a : ℝ) (ha : 0 < a) (n : ℕ)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) :
    pairSum p w x (fun k => k) n ≤
    (ENNReal.ofReal a)⁻¹ * pairSum p w x (fun k => ENNReal.ofReal (Real.exp (a*k))) n := by
  unfold pairSum
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun s => ENNReal.tsum_le_tsum fun t => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr ha).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  let k := pathCollisionLocalTime n s t
  have h := Real.add_one_le_exp (a * k)
  have he : a * k ≤ Real.exp (a * k) := by linarith
  simpa only [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal he

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
