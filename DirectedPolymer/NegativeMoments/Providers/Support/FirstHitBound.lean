module
public import DirectedPolymer.NegativeMoments.Providers.Support.LimitBound
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

omit mΩ in
lemma hits_disjoint (t : Ω → WithTop ℕ) :
    Pairwise (fun i j : ℕ => Disjoint {z | t z = (i : WithTop ℕ)} {z | t z = (j : WithTop ℕ)}) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj =>
    hij (WithTop.coe_eq_coe.mp (Eq.trans (Eq.symm hi) hj))

lemma down_bound [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    {F : Filtration ℕ mΩ} (ha : Adapted F W)
    (hm : Martingale (fun i z => (W i z).toReal) F P)
    (hw : ∀ i, Measurable (W i)) (ht : ∀ i, ∀ᵐ z ∂P, W i z ≠ ∞)
    (hl : ∀ᵐ z ∂P, Tendsto (fun n => W n z) atTop (𝓝 (Z z)))
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    P {z | (⨅ n, W n z) ≤ ENNReal.ofReal u} ≤
      ENNReal.ofReal u ^ r * (∫⁻ z, Z z ^ (-r) ∂P) := by
  let B := (∫⁻ z, Z z ^ (-r) ∂P)
  have hc : Tendsto (fun a : ℝ => ENNReal.ofReal a ^ r * B) (𝓝[>] u)
      (𝓝 (ENNReal.ofReal u ^ r * B)) :=
    ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).continuousWithinAt)
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hu) ENNReal.ofReal_ne_top).ne')
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with a ha'
  have hua : u < a := ha'
  let b := ENNReal.ofReal a
  have hb : 0 < b := ENNReal.ofReal_pos.mpr (hu.trans hua)
  have hf : b ≠ ∞ := ENNReal.ofReal_ne_top
  let t := hittingAfter W (Set.Iic b) 0
  let E := fun k : ℕ => {z | t z = (k : WithTop ℕ)}
  have hs : IsStoppingTime F t := ha.isStoppingTime_hittingAfter measurableSet_Iic
  have he (k) : MeasurableSet (E k) := F.le k _ (hs.measurableSet_eq k)
  have hd := hits_disjoint t
  have sub : {z | (⨅ n, W n z) ≤ ENNReal.ofReal u} ⊆ ⋃ k, E k := by
    intro z hz
    have h : (⨅ n, W n z) < b := lt_of_le_of_lt hz
      ((ENNReal.ofReal_lt_ofReal_iff (hu.trans hua)).mpr hua)
    obtain ⟨k,hk⟩ := iInf_lt_iff.mp h
    have hle : t z ≤ (k : WithTop ℕ) :=
      hittingAfter_le_iff.mpr ⟨k, ⟨Nat.zero_le _, le_rfl⟩, hk.le⟩
    obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp (hle.trans_lt (WithTop.coe_lt_top k)).ne
    exact Set.mem_iUnion.mpr ⟨j,hj.symm⟩
  have hsmall (k) (z) (hz : z ∈ E k) : W k z ≤ b := by
    change hittingAfter W (Set.Iic b) 0 z = (k : WithTop ℕ) at hz
    obtain ⟨j,hj,h⟩ := hittingAfter_le_iff.mp hz.le
    have h0 := hittingAfter_mem_set (u := W) (s := Set.Iic b) (ω := z) (n := 0)
      ⟨j, hj.1, h⟩
    rw [hz] at h0
    exact h0
  refine (measure_mono sub).trans ?_
  calc
    P (⋃ k, E k) = ∑' k, P (E k) := measure_iUnion hd he
    _ ≤ ∑' k, b ^ r * ∫⁻ z in E k, Z z ^ (-r) ∂P := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      have hi := (inverse_event_bounds hm hw ht hl hr (hs.measurableSet_eq k)).2
      have hpos : b ^ r ≠ 0 := (ENNReal.rpow_pos hb hf).ne'
      have hfin : b ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr.le hf
      rw [← one_mul (P (E k)), ← ENNReal.mul_inv_cancel hpos hfin, mul_assoc,
        ← ENNReal.rpow_neg, ← setLIntegral_const]
      apply mul_le_mul_right
      refine le_trans ?_ hi
      exact setLIntegral_mono_ae ((hw k).pow_const (-r)).aemeasurable.restrict
        (ae_of_all P fun z hz => inv_pow_anti hr (hsmall k z hz))
    _ ≤ b ^ r * B := by
      rw [ENNReal.tsum_mul_left, ← lintegral_iUnion he hd]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
