module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA3
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartComparable
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


set_option maxHeartbeats 900000 in
theorem neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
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
  let W : ℕ → Ω → ℝ := fun n η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le n) x).toReal
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  ∀ᵐ η ∂P, Wlim η = 0 →
    ∀ᶠ N : ℕ in atTop,
      c * (∑ n ∈ Finset.range N, I n η) ≤ -Real.log (W N η) ∧
      -Real.log (W N η) ≤ C * (∑ n ∈ Finset.range N, I n η)
) := by
  intro ν _ β hExp Y hne hy2 hl2
  let a := ∫ r, max 0 (Y r - 1) ∂ν
  have ha : 0 < a :=
    PredictiveOverlapAndSecondMoments.excess_positive ν β hExp Y (fun _ => rfl) hne
  let c := a^2/4
  have hc : 0 < c := by dsimp only [c]; positivity
  let B := max 1 (max (∫ r, Y r^2 ∂ν) (∫ r, (max 0 (-Real.log (Y r)))^2 ∂ν))
  have hB : 1 ≤ B := le_max_left _ _
  obtain ⟨C,hC,hu⟩ := DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.{u,0} B hB
  refine ⟨c/2,C+c/2,by positivity,by positivity,?_⟩
  intro d Ω _ p P _ ω hi hl x I W Wlim
  obtain ⟨v,hm,hvi,hvl,hvω⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let F := disorderFiltration v hm
  let V := fun (n : ℕ) η => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => v j η) 0 n (Nat.zero_le _) x).toReal
  let J := fun (n : ℕ) η =>
    let w := gibbsFactor β (fun j => v j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
    else 0
  let D := fun n η => -Real.log (V (n+1) η / V n η)
  have hs : ∀ n, Measurable[F (n+1)] (D n) ∧ MemLp (D n) 2 P ∧
      ∀ᵐ η ∂P, c * J n η ≤ P[D n | F n] η ∧ P[D n | F n] η ≤ C * J n η ∧
        P[fun ξ => D n ξ ^ 2 | F n] η ≤ C * J n η := by
    refine ratio_estimates p ν β hExp P v hm hvi hvl x
      (fun r => -Real.log r) measurable_id.log.neg
      (fun q => c * q) (fun q => C * q) (fun q => C * q) C
      (fun _ h => mul_le_of_le_one_right hC.le h.2) ?_
    intro π U hπ hsum hind hD hp Z q
    have hY := (normalizedDisorderWeight_mean_one ν β hExp).2
    have hD2 i : IdentDistrib (fun η => U i η ^ 2) (fun r => Y r ^ 2) P ν :=
      (hD i).comp (measurable_id.pow_const 2)
    have hDL i : IdentDistrib (fun η => (max 0 (-Real.log (U i η)))^2)
        (fun r => (max 0 (-Real.log (Y r)))^2) P ν :=
      (hD i).comp ((measurable_const.max measurable_id.log.neg).pow_const 2)
    have hDa i : (∫ η, max 0 (U i η - 1) ∂P) = a :=
      ((hD i).comp (measurable_const.max (measurable_id.sub measurable_const))).integral_eq
    have hpos i := Eventually.of_forall (f := ae P) (hp i)
    have h1 i := (hD i).integrable_iff.mpr hY.1
    have he i := (hD i).integral_eq.trans hY.2
    have h2 i := (hD2 i).integrable_iff.mpr hy2
    have h3 i : (∫ η, U i η ^ 2 ∂P) ≤ B :=
      (hD2 i).integral_eq.trans_le ((le_max_left _ _).trans (le_max_right _ _))
    have h4 i := (hDL i).integrable_iff.mpr hl2
    have h5 i : (∫ η, (max 0 (-Real.log (U i η)))^2 ∂P) ≤ B :=
      (hDL i).integral_eq.trans_le ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨_,_,hint,hup,hsq⟩ := hu P π hπ hsum U hind hpos h1 he h2 h3 h4 h5
    have hlo := DirectedPolymer.weightedMean_neg_log_expectation_ge a B ha hB P π hπ hsum
      U hind hpos h1 he h2 h3 h4 h5 (fun i => (hDa i).ge)
    dsimp only [Z]
    simp_rw [neg_sq,integral_neg]
    exact ⟨hint,hlo,hup,hsq⟩
  obtain ⟨_,_,hpos,hj,hb,_⟩ := past_and_layer p ν β hExp P v hm hvi hvl x
  have hconv := normalized_convergence F D J (fun n => (hs n).1) (fun n => (hs n).2.1)
    hj hb C hC.le (fun n => (hs n).2.2.mono fun _ h => h.2.2)
  have hc₀ := (strongDisorder_iff_not_summable_endpointOverlap
    ν β hExp hne hy2 p P v hvi hvl x).1
  filter_upwards [hvω,hconv,hpos,hc₀,ae_all_iff.mpr (fun n => (hs n).2.2)] with
    η hη hcη hp hchar hstep
  dsimp only [Wlim,I,W]
  rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
  intro h0
  exact log_comparison (fun n => J n η) (fun n => V n η) (fun n => P[D n | F n] η)
    (fun n => (hb n η).1) hp (hchar.1.mp h0) hc (C := C)
    (fun i => ⟨(hstep i).1,(hstep i).2.1⟩) hcη.2

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
