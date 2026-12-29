module
public import DirectedPolymer.NegativeMoments.Providers.Support.PathFacts
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.CrossFacts
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.ResultA2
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

open NegativeMoments.Proofs in
theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔
    ∃ r : ℝ, 0 < r ∧ r < q ∧ (⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x q hq hneg W
  obtain ⟨hm,hL,ht⟩ := path_facts p ν β e P ω hi hl x
  have hp (n) (z) : 0 < W n z := by
    dsimp only [W]
    rw [normalized_pointToPlane_eq]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  constructor
  · intro hw
    let V := fun n z => (W n z)⁻¹
    let H := fun a : ℝ => valueAtFirstCrossing V (ENNReal.ofReal a)
    have hmeas (a) : AEMeasurable (H a) P :=
      StoppedMoments.Proofs.crossing_aemeasurable P V (fun i => (hm i).inv) _
    have hlim : Tendsto (fun a => ∫⁻ z, min (H a z) 1 ∂P) atTop
        (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 1)
        (Eventually.of_forall fun a => (hmeas a).min aemeasurable_const)
        (Eventually.of_forall fun a => ae_of_all P fun _ => min_le_right _ _) (by simp) ?_
      filter_upwards [hw] with z hz
      obtain ⟨L,hpos,hz⟩ := hz
      apply tendsto_const_nhds.congr'
      filter_upwards [no_hit_eventually (W := W) (fun n => hp n z)
        (ENNReal.ofReal_pos.mpr hpos).ne' hz] with a han
      have h0 : H a z = 0 :=
        (firstCrossingTime_and_valueAtFirstCrossing V (ENNReal.ofReal a) z).2.2.1 han
      simp only [h0,zero_min]
    rw [lintegral_zero] at hlim
    obtain ⟨a,ha,hs⟩ := ((eventually_gt_atTop (1:ℝ)).and
      (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
    obtain ⟨_,hf,hval⟩ := reciprocal_hit P W hp hm a ha
    obtain ⟨C,_,hb⟩ := A2.{u} ν β e q hq hneg
    have hI : (∫⁻ z, H a z ^ q ∂P) < ∞ :=
      lt_of_le_of_lt (hb p P ω hi hl x a ha) ENNReal.ofReal_lt_top
    obtain ⟨r,hr,hrq,hr'⟩ := extend_order P le_rfl hq (hmeas a) hf hval
      (X := fun z => min (H a z) 1) (fun z hz => by simp [hz])
      (fun z hz => by rw [min_eq_right hz, ENNReal.rpow_zero]) hI hs
    exact ⟨r,hr,hrq,(uniform_negative_moment_bound_iff_first_downcrossing_moment
      p ν β e P ω hi hl x r hr).1.mpr ⟨a,ha,hr'⟩⟩
  · rintro ⟨r,hr,_,hb⟩
    let L := fun z => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e
      (fun j => ω j z) x
    have hI : (∫⁻ z, L z ^ (-r) ∂P) < ∞ :=
      (normalizedPointToPlane_negative_moment_limit_and_supremum
        p ν β e P ω hi hl x r hr).2.1.symm.trans_lt hb
    filter_upwards [ae_lt_top' (hL.pow_const (-r)) hI.ne,ht] with z hz h
    have hn : L z ≠ 0 := by
      change L z ^ (-r) < ∞ at hz
      intro he
      rw [he, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hr)] at hz
      exact lt_irrefl _ hz
    refine ⟨(L z).toReal, ENNReal.toReal_pos hn h.1, ?_⟩
    rw [ENNReal.ofReal_toReal h.1]
    exact h.2

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
