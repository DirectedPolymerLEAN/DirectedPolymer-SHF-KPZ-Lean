module
public import DirectedPolymer.NegativeMoments.Providers.Support.FirstHitBound
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingValue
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

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}

omit m in
lemma no_hit_eventually {W : ℕ → Ω → ℝ≥0∞} {z : Ω} {L : ℝ≥0∞}
    (hp : ∀ n, 0 < W n z) (hpos : L ≠ 0)
    (hc : Tendsto (fun n => W n z) atTop (𝓝 L)) :
    ∀ᶠ a : ℝ in atTop, firstCrossingTime (fun n y => (W n y)⁻¹) (ENNReal.ofReal a) z = ⊤ := by
  have ht : Tendsto (fun n => ((W n z)⁻¹).toReal) atTop (𝓝 (L⁻¹).toReal) :=
    (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.mpr hpos)).comp
      (tendsto_inv_iff.2 hc)
  obtain ⟨b,hb⟩ := ht.bddAbove_range
  filter_upwards [eventually_gt_atTop b] with a ha
  refine (firstCrossingTime_and_valueAtFirstCrossing _ _ _).2.1.mpr fun n _ => ?_
  exact (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.inv_ne_top.mpr (hp n).ne')).mpr
    (lt_of_le_of_lt (hb (Set.mem_range_self n)) ha)

lemma down_sum [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    {F : Filtration ℕ m} (ha : Adapted F W)
    (hm : Martingale (fun i z => (W i z).toReal) F P)
    (hw : ∀ i, Measurable (W i)) (ht : ∀ i, ∀ᵐ z ∂P, W i z ≠ ∞)
    (hl : ∀ᵐ z ∂P, Tendsto (fun n => W n z) atTop (𝓝 (Z z)))
    {r : ℝ} (hr : 0 < r) (a : ℝ≥0∞) :
    let V := fun n z => (W n z)⁻¹
    let E := ⋃ k : ℕ, {z | firstCrossingTime V a z = (k : WithTop ℕ)}
    MeasurableSet E ∧ (∫⁻ z, valueAtFirstCrossing V a z ^ r ∂P) ≤ ∫⁻ z in E, Z z ^ (-r) ∂P := by
  intro V E
  let t := firstCrossingTime V a
  let H := valueAtFirstCrossing V a
  let S := fun k : ℕ => {z | t z = (k : WithTop ℕ)}
  have hv : Adapted F V := fun n => (ha n).inv
  have hs : IsStoppingTime F t := hv.isStoppingTime_hittingAfter measurableSet_Ici
  have he (k) : MeasurableSet (S k) := F.le k _ (hs.measurableSet_eq k)
  have hem : MeasurableSet E := MeasurableSet.iUnion he
  refine ⟨hem, ?_⟩
  have hh : (fun z => H z ^ r) = E.indicator (fun z => H z ^ r) := by
    funext z
    by_cases hz : z ∈ E
    · exact (Set.indicator_of_mem hz (fun z => H z ^ r)).symm
    have hn : t z = ⊤ := by
      by_contra hn
      obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hn
      exact hz (Set.mem_iUnion.mpr ⟨j,hj.symm⟩)
    have h0 : H z = 0 := (firstCrossingTime_and_valueAtFirstCrossing V a z).2.2.1 hn
    rw [Set.indicator_of_notMem hz, h0, ENNReal.zero_rpow_of_pos hr]
  change (∫⁻ z, H z ^ r ∂P) ≤ ∫⁻ z in ⋃ k, S k, Z z ^ (-r) ∂P
  rw [hh,lintegral_indicator hem]
  unfold E
  rw [lintegral_iUnion he (hits_disjoint t), lintegral_iUnion he (hits_disjoint t)]
  refine ENNReal.tsum_le_tsum fun k => ?_
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (inverse_event_bounds hm hw ht hl hr (hs.measurableSet_eq k)).2
  filter_upwards [ae_restrict_mem (he k)] with z hz
  have hval : H z = V k z := (firstCrossingTime_and_valueAtFirstCrossing V a z).2.2.2 k hz
  rw [hval, ENNReal.rpow_neg]
  exact ENNReal.inv_rpow _ _

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
