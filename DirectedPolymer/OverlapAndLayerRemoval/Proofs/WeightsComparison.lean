module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsLoss
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

open PredictiveOverlapAndSecondMoments

set_option maxHeartbeats 950000 in
/-- Compare a positive mean-one weight with another nonnegative mean-one
weight whose second moment is controlled. Only the original weight needs
a bound on the first moment of its negative log. -/
theorem weights_comparison {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : ι → ℝ}
    {ν : Measure ℝ} {ξ : ι → Ω → ℝ} {Y X : ℝ → ℝ} {ε B H : ℝ}
    (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun ξ P) (hlaw : ∀ i, IdentDistrib (ξ i) id P ν)
    (hε : 0 ≤ ε) (hB : 1 ≤ B)
    (hym : Measurable Y) (hyp : ∀ r, 0 < Y r) (hyi : Integrable Y ν)
    (hy1 : (∫ r, Y r ∂ν) = 1)
    (hui : Integrable (fun r => max 0 (-Real.log (Y r))) ν)
    (hub : (∫ r, max 0 (-Real.log (Y r)) ∂ν) ≤ H)
    (hxm : Measurable X) (hxp : ∀ r, 0 ≤ X r) (hxi : Integrable X ν)
    (hx1 : (∫ r, X r ∂ν) = 1)
    (hx2 : Integrable (fun r => X r ^ 2) ν) (hxb : (∫ r, X r ^ 2 ∂ν) ≤ B)
    (hxy : ∀ r, X r ≤ Real.exp ε * Y r) :
    let Z := fun η => ∑' i, π i * Y (ξ i η)
    Integrable (fun η => Real.log (Z η)) P ∧
      0 ≤ -(∫ η, Real.log (Z η) ∂P) ∧
      -(∫ η, Real.log (Z η) ∂P) ≤ ε + ((1+16*H)*B)*(∑' i, π i ^ 2) := by
  intro Z
  let U := fun r => max 0 (-Real.log (Y r))
  let T := fun η => ∑' i, π i * X (ξ i η)
  let D := fun i η => (T η - π i * X (ξ i η) - 1)^2
  let S := ∑' i, π i ^ 2
  have hum : Measurable U := measurable_const.max hym.log.neg
  have hun (i : ι) (η) : 0 ≤ U (ξ i η) := le_max_left _ _
  have hu (i) : IdentDistrib (fun η => U (ξ i η)) U P ν := (hlaw i).comp hum
  have hy (i) : IdentDistrib (fun η => Y (ξ i η)) Y P ν := (hlaw i).comp hym
  have hx (i) : IdentDistrib (fun η => X (ξ i η)) X P ν := (hlaw i).comp hxm
  have hx' (i) : IdentDistrib (fun η => X (ξ i η) ^ 2) (fun r => X r ^ 2) P ν :=
    (hx i).comp (measurable_id.pow_const 2)
  have hX2 (i) := (hx' i).integrable_iff.mpr hx2
  have hXB (i) := (hx' i).integral_eq.trans_le hxb
  obtain ⟨hzs,hz,hz1⟩ := weights_mean_one (Y := fun i η => Y (ξ i η))
    hp hs (fun i => Eventually.of_forall fun η => hyp _)
    (fun i => (hy i).integrable_iff.mpr hyi) (fun i => (hy i).integral_eq.trans hy1)
  obtain ⟨hts,ht,hte,_,hv,hvb⟩ := mixture_moments (Y := fun i η => X (ξ i η))
    hp hs (hi.comp (fun _ => X) (fun _ => hxm))
    (fun i => Eventually.of_forall fun η => hxp _)
    (fun i => (hx i).integrable_iff.mpr hxi) hX2 hB hXB
  have ht1 : (∫ η, T η ∂P) = 1 := by
    simp_rw [fun i => (hx i).integral_eq.trans hx1, mul_one] at hte
    exact hte.unique hs
  change Integrable (fun η => (T η - ∫ u, T u ∂P)^2) P at hv
  change (∫ η, (T η - ∫ u, T u ∂P)^2 ∂P) ≤ B * S at hvb
  rw [ht1] at hv hvb
  have hd (i) : Integrable (D i) P ∧ (∫ η, D i η ∂P) ≤ 4 * B * S :=
    weights_omission_moment hv hvb (hX2 i) (hXB i) ht.aemeasurable
      (hx i).aemeasurable_fst (zero_le_one.trans hB)
      ((weight_sq hp hs).le_tsum i (fun _ _ => sq_nonneg _))
  have hind (i) : IndepFun (fun η => U (ξ i η)) (D i) P :=
    weights_indep_omit hi (fun i => (hlaw i).aemeasurable_fst) hxm hum hts i
  have hU (i) := (hu i).integrable_iff.mpr hui
  have hH (i) := (hu i).integral_eq.trans_le hub
  obtain ⟨hls,hl,_⟩ := weights_expectation_le hp hs hun hU hH
  have hprod (i) : (∫ η, U (ξ i η) * D i η ∂P) ≤ H * (4 * B * S) := by
    rw [(hind i).integral_fun_mul_eq_mul_integral (hU i).1 (hd i).1.1]
    exact mul_le_mul (hH i) (hd i).2 (integral_nonneg fun _ => sq_nonneg _)
      ((integral_nonneg (hun i)).trans (hH i))
  obtain ⟨hms,hm,hmb⟩ := weights_expectation_le (F := fun i η => U (ξ i η) * D i η)
    hp hs (fun i η => mul_nonneg (hun i η) (sq_nonneg _))
      (fun i => (hind i).integrable_mul (hU i) (hd i).1) hprod
  refine weights_integrate_loss hz hz1 ht ht1 hl hm hv hvb hmb ?_
  filter_upwards [hzs,hts,hls,hms] with η hη htη hlη hmη
  exact weights_loss_bound (Y := fun i => Y (ξ i η)) (X := fun i => X (ξ i η))
    hp hs (fun _ => hyp _) (fun _ => hxp _) hε (fun _ => hxy _)
    hη.1.hasSum htη.hasSum hlη.hasSum hmη.hasSum

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
