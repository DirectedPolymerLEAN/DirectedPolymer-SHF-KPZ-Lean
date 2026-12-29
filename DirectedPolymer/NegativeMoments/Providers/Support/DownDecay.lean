module
public import DirectedPolymer.NegativeMoments.Providers.Support.DownHits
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

lemma down_decay {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    {F : Filtration ℕ m} (ha : Adapted F W)
    (hm : Martingale (fun i z => (W i z).toReal) F P)
    (hw : ∀ i, Measurable (W i)) (ht : ∀ i, ∀ᵐ z ∂P, W i z ≠ ∞)
    (hp : ∀ i z, 0 < W i z)
    (hl : ∀ᵐ z ∂P, Tendsto (fun n => W n z) atTop (𝓝 (Z z)))
    (hz : Measurable Z) {r : ℝ} (hr : 0 < r) (hi : (∫⁻ z, Z z ^ (-r) ∂P) < ∞) :
    Tendsto (fun a : ℝ => (∫⁻ z, valueAtFirstCrossing (fun n y => (W n y)⁻¹)
      (ENNReal.ofReal a) z ^ r ∂P)) atTop (𝓝 0) := by
  let V := fun n z => (W n z)⁻¹
  let E := fun a : ℝ => ⋃ k : ℕ, {z | firstCrossingTime V (ENNReal.ofReal a) z = (k : WithTop ℕ)}
  let Y := fun z => Z z ^ (-r)
  have hb (a : ℝ) := down_sum ha hm hw ht hl hr (ENNReal.ofReal a)
  have he (a) : MeasurableSet (E a) := (hb a).1
  have hd : Tendsto (fun a => ∫⁻ z, (E a).indicator Y z ∂P)
      atTop (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' Y
      (Eventually.of_forall fun a => ((hz.pow_const _).indicator (he a)).aemeasurable)
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => Set.indicator_le_self _ _ _) hi.ne ?_
    filter_upwards [hl, ae_lt_top (hz.pow_const _) hi.ne] with z h h'
    have hn : Z z ≠ 0 := by
      intro h0
      rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hr)] at h'
      exact lt_irrefl _ h'
    apply tendsto_const_nhds.congr'
    filter_upwards [no_hit_eventually (W := W) (fun n => hp n z) hn h] with a hno
    symm
    apply Set.indicator_of_notMem
    intro hs
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hs
    exact WithTop.coe_ne_top ((show firstCrossingTime V (ENNReal.ofReal a) z = ↑j from hj).symm.trans hno)
  rw [lintegral_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => zero_le) (fun a => ?_)
  rw [lintegral_indicator (he a)]
  exact (hb a).2

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
