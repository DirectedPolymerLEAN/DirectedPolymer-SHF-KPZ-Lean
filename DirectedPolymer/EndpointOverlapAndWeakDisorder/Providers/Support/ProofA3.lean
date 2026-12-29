module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA2
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartWeights
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSeries
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

set_option maxHeartbeats 900000 in
theorem strongDisorder_iff_not_summable_endpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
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
  (∀ᵐ η ∂P,
    (Wlim η = 0 ↔ ¬ Summable (fun n => I n η)) ∧
    (Wlim η = 0 ↔ ¬ Summable (fun n => R n η))) ∧
  (StrongDisorder p ν β hExp P ω x ↔
    ∀ᵐ η ∂P, ¬ Summable (fun n => R n η))
) := by
  intro ν _ β hExp Y hne hy2 d Ω _ p P _ ω hi hl x I R Wlim
  obtain ⟨v,hm,hvi,hvl,hvω⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let F := disorderFiltration v hm
  let W := fun (n : ℕ) η => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => v j η) 0 n (Nat.zero_le _) x).toReal
  let J := fun (n : ℕ) η =>
    let w := gibbsFactor β (fun j => v j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
    else 0
  let D := fun n η => W (n+1) η / W n η - 1
  let B := max 1 (∫ r, Y r^2 ∂ν)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hs : ∀ n, Measurable[F (n+1)] (D n) ∧ MemLp (D n) 2 P ∧
      ∀ᵐ η ∂P, 0 ≤ P[D n | F n] η ∧ P[D n | F n] η ≤ 0 ∧
        P[fun ξ => D n ξ ^ 2 | F n] η ≤ B * J n η := by
    refine ratio_estimates p ν β hExp P v hm hvi hvl x
      (fun r => r - 1) (measurable_id.sub measurable_const)
      (fun _ => 0) (fun _ => 0) (fun q => B * q) B
      (fun _ h => mul_le_of_le_one_right hB0 h.2) ?_
    intro π U hπ hsum hu hD hp Z q
    have hY := (normalizedDisorderWeight_mean_one ν β hExp).2
    have h2 i : IdentDistrib (fun η => U i η ^ 2) (fun r => Y r ^ 2) P ν :=
      (hD i).comp (measurable_id.pow_const 2)
    obtain ⟨_,hz,he,_,hv,hv'⟩ := mixture_moments hπ hsum hu
      (fun i => Eventually.of_forall fun η => (hp i η).le)
      (fun i => (hD i).integrable_iff.mpr hY.1)
      (fun i => (h2 i).integrable_iff.mpr hy2) hB
      (fun i => (h2 i).integral_eq.trans_le (le_max_right _ _))
    have h1 i := (hD i).integral_eq.trans hY.2
    simp_rw [h1,mul_one] at he
    have he' := he.unique hsum
    rw [he'] at hv hv'
    have he0 : (∫ η, Z η ∂P) = 0 := by
      dsimp only [Z]
      rw [integral_sub hz (integrable_const _),he',integral_const,probReal_univ,one_smul,sub_self]
    exact ⟨hv,he0.ge,he0.le,hv'⟩
  obtain ⟨_,_,hpos,hj,hb,_⟩ := past_and_layer p ν β hExp P v hm hvi hvl x
  have hconv := normalized_convergence F D J (fun n => (hs n).1) (fun n => (hs n).2.1)
    hj hb B hB0 (fun n => (hs n).2.2.mono fun _ h => h.2.2)
  have hzero : ∀ᵐ η ∂P, ∀ n, P[D n | F n] η = 0 :=
    ae_all_iff.mpr fun n => (hs n).2.2.mono fun _ h => le_antisymm h.2.1 h.1
  have hchar : ∀ᵐ η ∂P, (Wlim η = 0 ↔ ¬ Summable (fun n => I n η)) ∧
      (Wlim η = 0 ↔ ¬ Summable (fun n => R n η)) := by
    filter_upwards [hvω,hconv,hzero,hpos,overlap_paths p ν β hExp P v hm hvi hvl x,
      summable_endpointOverlap_of_positive_partitionFunction_limit_ae ν β hExp hne p P ω hi hl x]
      with η hη hc hz hp hpath hweak
    have hpred : Wlim η = 0 ↔ ¬ Summable (fun n => I n η) := by
      constructor
      · intro he hs'
        dsimp only [I] at hs'
        dsimp only [Wlim] at he
        rw [show (fun j => ω j η) = (fun j => v j η) from funext hη] at he hs'
        simp_rw [hz,sub_zero] at hc
        have ht := hpath.2.2
        rw [he,ENNReal.toReal_zero] at ht
        exact product_not_zero (fun n => J n η) (fun n => W n η) (fun n => (hb n η).1)
          hp hs' hc ht
      · intro hn
        by_contra h
        exact hn (hweak (pos_iff_ne_zero.mpr h)).1
    refine ⟨hpred,hpred.trans (not_congr ?_)⟩
    dsimp only [I,R]
    rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
    exact overlap_transfer p _ x hpath.1
  have hwlim : ∀ᵐ η ∂P, Tendsto
      (fun n : ℕ => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) atTop (𝓝 (Wlim η)) := by
    filter_upwards [hvω,(normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
      p ν β hExp P v hm hvi hvl x).2.2.2] with η hη hc
    dsimp only [Wlim]
    rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
    exact hc.2
  refine ⟨hchar,?_⟩
  constructor
  · intro h
    filter_upwards [h,hwlim,hchar] with η hη hη' hη''
    exact hη''.2.mp (tendsto_nhds_unique hη' hη)
  · intro h
    filter_upwards [h,hwlim,hchar] with η hη hη' hη''
    rwa [hη''.2.mpr hη] at hη'

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
