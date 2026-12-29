module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.Layer
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.Transfer
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open FreeEnergy MixedSecondMomentsAndOverlap.Proofs PredictiveOverlapAndSecondMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hlg : Integrable (fun r => max 0 (-Real.log (normalizedDisorderWeight ν β he r).val)) ν)
    (hs : normalizedDisorderWeightVariance ν β he * referenceWalkCollisionGreenFunction p < 1)

include hm hi hl hlg hs in
set_option maxHeartbeats 2400000 in
theorem stoppedStep (k : ℕ) (l : ℝ) :
    let W := fun (k : ℕ) (η : Ω) =>
      (normalizedPointToPlanePartitionFunction p ν β he (fun j => ω j η) 0 k (Nat.zero_le _) 0).toReal
    let A := fun k : ℕ => {η | ∀ i, i ≤ k → 1/2 ≤ W i η}
    let v := (normalizedDisorderWeightVariance ν β he).toReal
    let H := ∫ r, max 0 (-Real.log (normalizedDisorderWeight ν β he r).val) ∂ν
    let C := (1 + 16 * H) * (1 + v)
    v * (∫ z in A k, Real.log (W k z) - Real.log (W (k+1) z) + l*(W k z-W (k+1) z) ∂P)
      ≤ 4*C*((∫ z, W (k+1) z ^ 2 ∂P) - ∫ z, W k z ^ 2 ∂P) := by
  intro W A v H C
  let V := fun z j => ω j z
  let S := {j : ℕ+ × LatticeSite d | k < j.1.val}
  let R := fun z j => resample S ω j z
  let U := fun (i : ℕ) (ξ : ℕ+ × LatticeSite d → ℝ) =>
    normalizedPointToPlanePartitionFunction p ν β he ξ 0 i (Nat.zero_le _) 0
  let F := fun i ξ => (U i ξ).toReal
  let E := fun j : ℕ => {η | ∀ i, i ≤ j → 1/2 ≤ F i η}
  have hV : Measurable V := Measurable.of_eval hm
  have hd : IdentDistrib V R P (P.prod P) := identDistrib_resample S hm hi
  have hU (i) : Measurable (U i) :=
    (normalized_partitionFunctions_measurable p ν β he
      (fun j (ξ : ℕ+ × LatticeSite d → ℝ) => ξ j) 0 i (Nat.zero_le _)
      (fun j _ _ => measurable_pi_apply j) 0).2
  have hF (i) : Measurable (F i) := (hU i).ennreal_toReal
  have hpast : ∀ i, i ≤ k → ∀ z y, F i (R (z,y)) = F i (V z) :=
    pastValues p ν β he ω k
  have hA := transportAlive F V R k hpast
  have hL (i) : Integrable (fun z => Real.log (W i z)) P :=
    (logFinite p ν β he hlg P ω hl hi).2 0 i
  have hfin (i) : ∀ᵐ z ∂P, 0 < U i (V z) ∧ U i (V z) < ∞ :=
    ((logFinite p ν β he hlg P ω hl hi).1).mono fun z hz => hz 0 i
  have hr (i) : ∀ᵐ z ∂P, ∀ᵐ y ∂P, U i (R (z,y)) ≠ ∞ := by
    apply Measure.ae_ae_of_ae_prod (p := fun a => U i (R a) ≠ ∞)
    exact (hd.comp (hU i)).ae_snd (p := fun r => r ≠ ∞)
      (measurableSet_singleton _).compl ((hfin i).mono fun _ h => h.2.ne)
  have hC : 0 ≤ C := by
    have hH : 0 ≤ H := integral_nonneg fun _ => le_max_left _ _
    have hv : 0 ≤ v := ENNReal.toReal_nonneg
    unfold C
    positivity
  have hi2 (i) : MemLp (W i) 2 P := (uniformSecond p ν β he P ω hi hl hs 0 i).1
  have hi1 (i) := (hi2 i).integrable (by norm_num)
  let f := fun ξ => v * (Real.log (F k ξ) - Real.log (F (k+1) ξ) + l*(F k ξ-F (k+1) ξ))
  let g := fun ξ => 4*C*(F (k+1) ξ ^ 2-F k ξ ^ 2)
  have hif : Integrable (fun z => f (V z)) P :=
    (((hL k).sub (hL (k+1))).add (((hi1 k).sub (hi1 (k+1))).const_mul l)).const_mul v
  have hig : Integrable (fun z => g (V z)) P :=
    ((hi2 (k+1)).integrable_sq.sub (hi2 k).integrable_sq).const_mul _
  rw [← integral_sub (hi2 (k+1)).integrable_sq (hi2 k).integrable_sq,
      ← integral_const_mul, ← integral_const_mul]
  refine integrateFuture P V R hV hd (E k) (aliveMeasurable hF k) (hA k le_rfl) f g
    (by unfold f; fun_prop) (by unfold g; fun_prop) hif hig ?_
  have hq : Integrable (fun a => F (k+1) (R a)^2) (P.prod P) :=
    ((hd.comp ((hF (k+1)).pow_const 2)).integrable_iff).mp (hi2 (k+1)).integrable_sq
  filter_upwards [hfin k, hr (k+1), hq.prod_right_ae] with z hz hrz h2
  have hw := ENNReal.toReal_pos hz.1.ne' hz.2.ne
  have hu := (WposFinite p ν β he (V z) 0 k (Nat.zero_le _) 0).2.mp hz.2.ne
  let π := predictiveEndpointProbability p (gibbsFactor β (V z)) 0 (k+1) (Nat.succ_pos k) 0 hu
  obtain ⟨hπ,hp,_⟩ := predictiveEndpointProbability_normalization_and_overlap_bounds
    p (gibbsFactor β (V z)) 0 (k+1) (Nat.succ_pos k) 0 hu
  let j := fun i : LatticeSite d => ((⟨k+1,Nat.succ_pos k⟩ : ℕ+),i)
  have hf : ∀ᵐ y ∂P, 0 < F (k+1) (R (z,y)) ∧
      (∑' i, π i * (normalizedDisorderWeight ν β he (ω (j i) y)).val) =
      F (k+1) (R (z,y)) / F k (V z) := by
    filter_upwards [hrz] with y hy
    refine ⟨ENNReal.toReal_pos (WposFinite p ν β he (R (z,y)) 0 (k+1) (Nat.zero_le _) 0).1.ne' hy,?_⟩
    have ha : ∀ i : ℕ+ × LatticeSite d, 0 < i.1.val → i.1.val ≤ k → V z i = R (z,y) i := by
      intro i _ h
      simp only [R,V,S,resample,Set.mem_ofPred_eq,ite_eq_right (not_lt.mpr h)]
    obtain ⟨hq',hw'⟩ := normalized_partitionFunctions_congr_on p ν β he (V z) (R (z,y)) 0 k
      (Nat.zero_le _) ha 0
    have hprev := (WposFinite p ν β he (R (z,y)) 0 k (Nat.zero_le _) 0).2.mp
      (hw' ▸ (show normalizedPointToPlanePartitionFunction p ν β he (V z) 0 k (Nat.zero_le _) 0 ≠ ∞ from hz.2.ne))
    have hnext := (WposFinite p ν β he (R (z,y)) 0 (k+1) (Nat.zero_le _) 0).2.mp hy
    have eq : π = predictiveEndpointProbability p (gibbsFactor β (R (z,y))) 0 (k+1)
        (Nat.succ_pos k) 0 hprev := by
      funext i
      dsimp only [π]
      rw [prediction_eq p ν β he (V z) 0 k hu, prediction_eq p ν β he (R (z,y)) 0 k hprev]
      simp_rw [hq',hw']
    rw [← hpast k le_rfl z y, eq]
    refine Eq.trans ?_ (normalizedPointToPlane_ratio_eq_predictive_weighted_mean p ν β he
      (R (z,y)) 0 (k+1) (Nat.succ_pos k) 0 hprev hnext).tsum_eq
    apply tsum_congr
    intro i
    have hj : R (z,y) (j i) = ω (j i) y := ite_eq_left (show k < k+1 from Nat.lt_succ_self _)
    exact congrArg (fun r => predictiveEndpointProbability p (gibbsFactor β (R (z,y))) 0 (k+1)
      (Nat.succ_pos k) 0 hprev i * (normalizedDisorderWeight ν β he r).val) hj.symm
  obtain ⟨hn,hb⟩ := layerEstimate ν β he hlg (finiteTilt hs) P (fun i => ω (j i))
    (hi.precomp (g := j) (fun _ _ h => congrArg Prod.snd h)) (fun i => hl (j i))
    π (fun i => (hp i).1) hπ (F k (V z)) hw _ hf h2 l
  dsimp only [f,g]
  simp_rw [hpast k le_rfl z]
  rw [integral_const_mul, integral_const_mul,
    integral_sub h2 (integrable_const _), integral_const, probReal_univ,one_smul]
  exact ⟨fun hz' => hb (hz' k le_rfl), fun _ => mul_nonneg (by positivity) hn⟩

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
