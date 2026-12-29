module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartTransfer
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartDrift
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

theorem summable_endpointOverlap_of_positive_partitionFunction_limit_ae : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let I : ℕ → Ω → ℝ := fun n η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
    else 0
  let R : ℕ → Ω → ℝ := fun n η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 (n + 1) (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 (n + 1) (Nat.zero_le _) x h
        (n + 1) (n + 1) (Nat.zero_le _) le_rfl le_rfl
    else 0
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  ∀ᵐ η ∂P, 0 < Wlim η →
    Summable (fun n => I n η) ∧ Summable (fun n => R n η)
) := by
  intro ν _ β hExp Y hne d Ω _ p P _ ω hi hl x I R Wlim
  obtain ⟨v,hm,hvi,hvl,hvω⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let F := disorderFiltration v hm
  let W := fun (n : ℕ) η => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => v j η) 0 n (Nat.zero_le _) x).toReal
  let J := fun (n : ℕ) η =>
    let w := gibbsFactor β (fun j => v j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
    else 0
  let a := ∫ r, max 0 (Y r - 1) ∂ν
  have ha : 0 < a := excess_positive ν β hExp Y (fun _ => rfl) hne
  obtain ⟨hw,hint,hp,hj,hb,_⟩ := past_and_layer p ν β hExp P v hm hvi hvl x
  have hd : ∀ᵐ η ∂P, Summable (fun n => J n η * Real.sqrt (W n η)) := by
    apply root_summability F W J hw hint hp hj hb (c := a^2/16) (by positivity)
    have hh := ratio_estimates p ν β hExp P v hm hvi hvl x
      (fun r => -Real.sqrt r) measurable_id.sqrt.neg
      (fun i => a^2/16 * i - 1) (fun _ => 0) (fun _ => 1) 1 (fun _ _ => le_rfl)
    have hstep : ∀ (π : LatticeSite d → ℝ) (U : LatticeSite d → Ω → ℝ),
        (∀ i, 0 ≤ π i) → HasSum π 1 → iIndepFun U P →
        (∀ i, IdentDistrib (U i) Y P ν) → (∀ i η, 0 < U i η) →
        let Z := fun ξ => -Real.sqrt (∑' i, π i * U i ξ)
        Integrable (fun ξ => Z ξ ^ 2) P ∧ a^2/16 * (∑' i, π i^2) - 1 ≤ (∫ ξ, Z ξ ∂P) ∧
          (∫ ξ, Z ξ ∂P) ≤ 0 ∧ (∫ ξ, Z ξ ^ 2 ∂P) ≤ 1 := by
      intro π U hπ hs hu hD hpos Z
      have hY := (normalizedDisorderWeight_mean_one ν β hExp).2
      have he (i) : (∫ η, max 0 (U i η - 1) ∂P) = a :=
        ((hD i).comp (measurable_const.max (measurable_id.sub measurable_const))).integral_eq
      obtain ⟨hz,ho,hz'⟩ := root_drift hπ hs hu (fun i => Eventually.of_forall (hpos i))
        (fun i => (hD i).integrable_iff.mpr hY.1) (fun i => (hD i).integral_eq.trans hY.2)
        ha (fun i => (he i).ge)
      have heq : (fun ξ => Z ξ ^ 2) = fun ξ => ∑' i, π i * U i ξ := by
        funext ξ
        dsimp only [Z]
        rw [neg_sq,Real.sq_sqrt (tsum_nonneg (fun i => mul_nonneg (hπ i) (hpos i ξ).le))]
      rw [heq]
      refine ⟨hz, ?_,integral_nonpos (fun _ => neg_nonpos.mpr (Real.sqrt_nonneg _)),ho.le⟩
      dsimp only [Z]
      rw [integral_neg]
      linarith only [hz']
    intro n D
    have h := hh hstep n
    exact ⟨h.2.1.integrable (by norm_num),h.2.2.mono fun _ a' => a'.1⟩
  filter_upwards [hvω,hd,overlap_paths p ν β hExp P v hm hvi hvl x] with η hη hdη hpath
  dsimp only [I,R,Wlim]
  rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
  intro h
  have hs := summable_of_pos_limit (fun n => J n η) (fun n => W n η)
    (fun n => (hb n η).1) hpath.2.2 (ENNReal.toReal_pos h.ne' hpath.2.1) hdη
  exact ⟨hs, (overlap_transfer p _ x hpath.1).mp hs⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
