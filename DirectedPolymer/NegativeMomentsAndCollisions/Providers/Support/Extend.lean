module
public import DirectedPolymer.NegativeMoments.Providers.Support.DownHits
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma extend_order {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    {H X : Ω → ℝ≥0∞} {q r : ℝ} (hr : 0 ≤ r) (hrq : r < q)
    (hm : AEMeasurable H P) (hfinite : ∀ z, H z ≠ ∞)
    (hval : ∀ z, H z = 0 ∨ 1 ≤ H z)
    (hn : ∀ z, H z = 0 → X z = 0)
    (he : ∀ z, 1 ≤ H z → X z = H z ^ r)
    (hq : (∫⁻ z, H z ^ q ∂P) < ∞) (hi : (∫⁻ z, X z ∂P) < 1) :
    ∃ s : ℝ, r < s ∧ s < q ∧ (∫⁻ z, H z ^ s ∂P) < 1 := by
  have ht : Tendsto (fun s : ℝ => ∫⁻ z, H z ^ s ∂P) (𝓝[>] r) (𝓝 (∫⁻ z, X z ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun z => H z ^ q)
      (Eventually.of_forall fun s => hm.pow_const _) ?_ hq.ne ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hrq)] with s hs hs'
      have hs0 : 0 < s := hr.trans_lt hs
      refine ae_of_all P fun z => ?_
      rcases hval z with h|h
      · rw [h, ENNReal.zero_rpow_of_pos hs0]
        exact bot_le
      exact ENNReal.rpow_le_rpow_of_exponent_le h (le_of_lt hs')
    · refine ae_of_all P fun z => ?_
      rcases hval z with h|h
      · rw [hn z h,h]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ENNReal.zero_rpow_of_pos (hr.trans_lt hs)).symm
      rw [he z h]
      have hz := ENNReal.toReal_pos (zero_lt_one.trans_le h).ne' (hfinite z)
      have hc : Continuous (fun s : ℝ => ENNReal.ofReal ((H z).toReal ^ s)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.rpow continuous_id (fun _ => Or.inl hz.ne'))
      have heq (s : ℝ) (hs : 0 ≤ s) : ENNReal.ofReal ((H z).toReal ^ s) = H z ^ s := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hz.le hs, ENNReal.ofReal_toReal (hfinite z)]
      have ht' := (hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Set.Ioi r))
      rw [heq r hr] at ht'
      apply ht'.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact heq s (hr.trans (le_of_lt hs))
  obtain ⟨s,hs,hs',h⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Set.Ioi r))).and
    ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hrq))).and
      (ht.eventually (gt_mem_nhds hi)))).exists
  exact ⟨s,hs,hs',h⟩

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
