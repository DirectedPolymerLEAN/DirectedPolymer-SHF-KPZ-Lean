module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.LogMoment
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.Shift
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA2
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA4
public import DirectedPolymer.TiltedBlocksAndDisorder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


theorem normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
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
  let F := normalizedFreeEnergy p ν β hExp hAbs
  ∀ᵐ η ∂P,
    (F < 0 ↔ 0 < Filter.liminf
      (fun N : ℕ => (∑ n ∈ Finset.range N, I n η) / (N : ℝ)) atTop) ∧
    (F < 0 ↔ 0 < Filter.liminf
      (fun N : ℕ => (∑ n ∈ Finset.range N, R n η) / (N : ℝ)) atTop)
) := by
  intro ν _ β hExp Y hne h2 hop
  obtain ⟨hAbs,hl⟩ := log_weight_of_opposite_moment ν β hExp hne hop
  obtain ⟨c,C,hc,hC,hbounds⟩ :=
    neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.{u}
      ν β hExp hne h2 hl
  refine ⟨hAbs, ?_⟩
  intro d Ω _ p P _ ω hi hw x I R F
  let W (n : ℕ) (η : Ω) :=
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le _) x).toReal
  let Wlim := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j η) x
  have hf : ∀ᵐ η ∂P, F < 0 → Wlim η = 0 := by
    by_cases hn : F < 0
    · have hz := strongDisorder_of_normalizedFreeEnergy_neg p ν β hExp hAbs P ω hw hi x hn
      filter_upwards [hz] with η hη
      exact fun _ => hη.liminf_eq
    · exact ae_of_all P fun _ h => (hn h).elim
  filter_upwards [(normalizedFreeEnergy_ae_L1_limit p ν β hExp hAbs P ω hw hi hop).1,
    endpoint_bounds_ae p ν β hExp hAbs P ω hi hw x, hbounds p P ω hi hw x,
    summable_endpointOverlap_of_positive_partitionFunction_limit_ae ν β hExp hne p P ω hi hw x,
    hf] with η hlim hIR hcomp hsum hforce
  suffices h : (F < 0 ↔
      0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, I n η) / (N : ℝ)) atTop)
      from ⟨h,h.trans hIR.2⟩
  by_cases hz : Wlim η = 0
  · have ht : Tendsto (fun N : ℕ => (-Real.log (W N η)) / (N : ℝ)) atTop (𝓝 (-F)) := by
      let g (n : ℕ) : ℕ+ := ⟨n+1, Nat.zero_lt_succ _⟩
      have hg : Tendsto g atTop atTop := by
        refine tendsto_atTop.2 fun a => ?_
        filter_upwards [eventually_ge_atTop a.val] with n hn
        exact hn.trans (Nat.le_succ _)
      apply (tendsto_add_atTop_iff_nat 1).mp
      simp only [neg_div]
      exact ((hlim x).comp hg).neg
    exact pos_liminf_of_comparison_iff (fun n => I n η) (fun n => -Real.log (W n η))
      F c C hc hC hIR.1 ht (hcomp hz)
  · have hnot : ¬ F < 0 := fun hn => hz (hforce hn)
    exact iff_of_false hnot
      (pos_liminf_averages_false_of_summable _ (hsum (pos_of_ne_zero hz)).1)

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
