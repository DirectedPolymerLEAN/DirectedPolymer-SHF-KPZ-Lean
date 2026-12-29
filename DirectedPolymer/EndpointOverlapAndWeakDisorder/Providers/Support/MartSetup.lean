module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartFresh
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSqrt
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

variable {d : ℕ+} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)

include hi hl in
theorem past_and_layer :
    let F := disorderFiltration ω hm
    let Y := fun r => (normalizedDisorderWeight ν β hExp r).val
    let W := fun (n : ℕ) η => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal
    let I := fun (n : ℕ) η =>
      let w := gibbsFactor β (fun j => ω j η)
      if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
        predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
      else 0
    (∀ n, Measurable[F n] (W n)) ∧ (∀ n, Integrable (W n) P) ∧
    (∀ᵐ η ∂P, ∀ n, 0 < W n η) ∧
    (∀ n, Measurable[F n] (I n)) ∧ (∀ n η, I n η ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ n, ∃ (G : MeasurableSpace Ω) (X U : Ω → LatticeSite d → ℝ),
      let _ : MeasurableSpace Ω := mΩ
      G ≤ mΩ ∧ Indep (F n) G P ∧ Measurable[F n] X ∧ Measurable[G] U ∧
      iIndepFun (fun i η => U η i) P ∧
      (∀ i, IdentDistrib (fun η => U η i) Y P ν) ∧
      (∀ i η, 0 < U η i) ∧
      ∀ᵐ η ∂P, (∀ i, 0 ≤ X η i) ∧ HasSum (X η) 1 ∧
        I n η = ∑' i, (X η i)^2 ∧
        W (n+1) η / W n η = ∑' i, X η i * U η i := by
  intro F Y W I
  let V (n : ℕ) η := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le _) x
  let Q (n : ℕ) (y : LatticeSite d) η := normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le _) x y
  let X (n : ℕ) η (i : LatticeSite d) :=
    ∑' z, (Q n z η / V n η).toReal * (p (i-z)).toReal
  have hQ (n) := partitionFunctions_measurable_past p ν β hExp ω hm 0 n (Nat.zero_le n) x
  have hV (n) : Measurable[F n] (V n) := (hQ n).2
  have hX (n) : Measurable[F n] (X n) := by
    let : MeasurableSpace Ω := F n
    exact Measurable.of_eval fun i => Measurable.tsum fun z =>
      (((hQ n).1 z).div (hV n)).ennreal_toReal.mul measurable_const
  have hFin (n) : ∀ᵐ η ∂P, V n η ≠ ∞ :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P ω hm hi hl
      0 n (Nat.zero_le _) x).2.2
  have hx (n η) (h : pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 n (Nat.zero_le _) x ≠ ∞) :
      predictiveEndpointProbability p (gibbsFactor β (fun j => ω j η)) 0 (n+1)
        (Nat.zero_lt_succ n) x h = X n η :=
    funext (prediction_eq p ν β hExp (fun j => ω j η) x n h)
  have hpos (n η) := WposFinite p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  refine ⟨fun n => (hV n).ennreal_toReal, fun n =>
    (MartingaleLimits.canonical_real_martingale p ν β hExp P ω hm hi hl x).integrable n,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hFin] with η hη
    exact fun n => ENNReal.toReal_pos (hpos n η).1.ne' (hη n)
  · intro n
    let : MeasurableSpace Ω := F n
    have he : I n = fun η => if V n η = ∞ then 0 else ∑' i, X n η i ^ 2 := by
      funext η
      dsimp only [I]
      by_cases h : V n η = ∞
      · rw [ite_eq_left h, dite_eq_right (fun h' => (hpos n η).2.mpr h' h)]
      · rw [ite_eq_right h, dite_eq_left ((hpos n η).2.mp h), predictiveEndpointOverlap,hx]
    rw [he]
    exact measurable_const.ite (measurableSet_eq_fun (hV n) measurable_const)
      (Measurable.tsum fun i => ((measurable_pi_apply i).comp (hX n)).pow_const 2)
  · intro n η
    dsimp only [I]
    split
    · rename_i h
      have h' := predictiveEndpointProbability_normalization_and_overlap_bounds p _
        0 (n+1) (Nat.succ_pos _) x h
      exact ⟨h'.2.2.2.1.le,h'.2.2.2.2⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · intro n
    let j (i : LatticeSite d) := ((⟨n+1,Nat.succ_pos n⟩ : ℕ+),i)
    let G := ⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
      MeasurableSpace.comap (ω q) (borel ℝ)
    let _ : MeasurableSpace Ω := mΩ
    let U := fun η i => Y (ω (j i) η)
    have hY : Measurable Y := ((measurable_const.mul measurable_id).sub measurable_const).exp
    have hU : Measurable[G] U := by
      let : MeasurableSpace Ω := G
      refine Measurable.of_eval fun i => hY.comp (Measurable.of_comap_le ?_)
      exact le_iSup_of_le (j i) (le_iSup_of_le (Nat.lt_succ_self n) le_rfl)
    refine ⟨G,X n,U,iSup_le fun q => iSup_le fun _ => (hm q).comap_le,
      DisorderPhases.past_future_independent P ω hm hi n,hX n,hU,
      (hi.precomp (g := j) (fun _ _ e => congrArg Prod.snd e)).comp
        (fun _ => Y) (fun _ => hY),fun i => (hl (j i)).comp hY,
      fun i η => Subtype.property _, ?_⟩
    filter_upwards [hFin n,hFin (n+1)] with η ha hb
    have h := (hpos n η).2.mp ha
    have h' := (hpos (n+1) η).2.mp hb
    have hs := predictiveEndpointProbability_normalization_and_overlap_bounds p _
      0 (n+1) (Nat.succ_pos _) x h
    rw [hx n η h] at hs
    refine ⟨fun i => (hs.2.1 i).1, hs.1, ?_, ?_⟩
    · dsimp only [I]
      rw [dite_eq_left h,predictiveEndpointOverlap,hx]
    · have he := (normalizedPointToPlane_ratio_eq_predictive_weighted_mean p ν β hExp
        (fun q => ω q η) 0 (n+1) (Nat.succ_pos _) x h h').tsum_eq
      rw [hx n η h] at he
      exact he.symm

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
