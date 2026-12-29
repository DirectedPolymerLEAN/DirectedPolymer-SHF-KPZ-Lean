module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitMaximal
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Fix a small error probability, then find one deterministic positive
lower bound that works for every sufficiently late horizon outside that error. -/
theorem visit_eventual_lower {W : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (W n))
    (hw : ∀ᵐ η ∂P, ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => W n η) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (b : ℝ), 0 < b ∧ P.real {η | ∃ n ≥ m, W n η < b} ≤ ε := by
  let b := fun m : ℕ => (1:ℝ) / (m + 1)
  let A := fun m : ℕ => {η | ∃ n ≥ m, W n η < b m}
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Antitone A := by
    intro i j hij η hη
    obtain ⟨n,hn,h⟩ := hη
    exact ⟨n,hij.trans hn,h.trans_le (by unfold b; gcongr)⟩
  have hm' (m) : MeasurableSet (A m) := by
    have he : A m = ⋃ n : ℕ, ⋃ (_ : m ≤ n), {η | W n η < b m} := by
      ext η
      simp [A]
    rw [he]
    exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ =>
      measurableSet_lt (hm n) measurable_const))
  have hz : P (⋂ m, A m) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hw] with η hη
    obtain ⟨L,hL,hl⟩ := hη
    have ht := hl.eventually (lt_mem_nhds (show L/2 < L from half_lt_self hL))
    obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.and (hb.eventually (gt_mem_nhds (half_pos hL))))
    intro he
    obtain ⟨n,hn,h⟩ := Set.mem_iInter.mp he m
    exact ((hm n hn).1.trans (h.trans (hm m le_rfl).2)).false
  have hlim : Tendsto (fun m => P.real (A m)) atTop (𝓝 0) := by
    have hl := tendsto_measure_iInter_atTop (μ := P) (fun i => (hm' i).nullMeasurableSet) ha
      ⟨0,measure_ne_top P _⟩
    rw [hz] at hl
    exact (ENNReal.tendsto_toReal_zero_iff (f := P ∘ A) (fun _ => measure_ne_top _ _)).mpr hl
  obtain ⟨m,h⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨m,b m,by unfold b; positivity,h.le⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
