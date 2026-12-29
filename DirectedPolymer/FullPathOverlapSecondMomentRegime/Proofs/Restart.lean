module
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

open FreeEnergy MixedSecondMomentsAndOverlap.Proofs

/-- The logarithmic mixture inequality for each fixed past. The suffix
variables all use the same fresh disorder. -/
theorem restartInner {ι Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (r : ι → ℝ≥0∞) (U : ℝ≥0∞) (X : ι → Ω → ℝ≥0∞) (V : Ω → ℝ≥0∞)
    (hr : (∑' i, r i) = U) (ha : 0 < U ∧ U ≠ ∞)
    (hX : ∀ᵐ b ∂Q, ∀ i, 0 < X i b ∧ X i b ≠ ⊤)
    (hVa : ∀ᵐ b ∂Q, 0 < V b ∧ V b ≠ ⊤)
    (hEq : ∀ b, V b = ∑' i, r i * X i b)
    (hIa : Integrable (fun b => Real.log (V b).toReal) Q)
    (hXint : ∀ i, Integrable (fun b => Real.log (X i b).toReal) Q)
    (c : ℝ) (hXmean : ∀ i, (∫ b, Real.log (X i b).toReal ∂Q) = c) :
    Real.log U.toReal + c ≤ ∫ b, Real.log (V b).toReal ∂Q := by
  let s := fun i => r i / U
  let W := fun b => V b / U
  have hs : (∑' i, s i) = 1 := by
    simp only [s, div_eq_mul_inv, ENNReal.tsum_mul_right, hr]
    exact ENNReal.mul_inv_cancel ha.1.ne' ha.2
  have hWfin : ∀ᵐ b ∂Q, W b ≠ ⊤ :=
    hVa.mono (fun b hb => ENNReal.div_ne_top hb.2 ha.1.ne')
  have hWlog : (fun b => Real.log (W b).toReal) =ᵐ[Q]
      (fun b => Real.log (V b).toReal - Real.log U.toReal) := by
    filter_upwards [hVa] with b hb
    exact (congrArg Real.log (ENNReal.toReal_div (V b) U)).trans
      (Real.log_div (ENNReal.toReal_pos hb.1.ne' hb.2).ne'
        (ENNReal.toReal_pos ha.1.ne' ha.2).ne')
  have hWi : Integrable (fun b => Real.log (W b).toReal) Q :=
    (hIa.sub (integrable_const _)).congr hWlog.symm
  have hLower : ∀ᵐ b ∂Q, (∑' i, s i * ENNReal.ofReal (X i b).toReal) ≤ W b := by
    filter_upwards [hX] with b hb
    apply le_of_eq
    simp_rw [ENNReal.ofReal_toReal (hb _).2]
    dsimp only [s, W]
    simp_rw [div_eq_mul_inv, mul_right_comm (r _) U⁻¹]
    rw [ENNReal.tsum_mul_right, hEq]
  have hj := expected_log_countable_mixture_ge_ae Q s hs
    (fun i b => (X i b).toReal)
    (hX.mono (fun b hb i => ENNReal.toReal_pos (hb i).1.ne' (hb i).2))
    W hWfin hLower hWi hXint c hXmean
  rw [integral_congr_ae hWlog, integral_sub hIa (integrable_const _), integral_const,
    probReal_univ, one_smul] at hj
  linarith only [hj]

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hlg : Integrable (fun r => max 0 (-Real.log (normalizedDisorderWeight ν β he r).val)) ν)
    (hs : normalizedDisorderWeightVariance ν β he * referenceWalkCollisionGreenFunction p < 1)

include hm hi hl hlg in
set_option maxHeartbeats 1800000 in
theorem restart (j n : ℕ) (D : ℝ) :
    let W := fun (k : ℕ) (η : Ω) =>
      (normalizedPointToPlanePartitionFunction p ν β he (fun j => ω j η) 0 k (Nat.zero_le _) 0).toReal
    let A := fun k : ℕ => {η | ∀ i, i ≤ k → 1/2 ≤ W i η}
    (-(∫ z, Real.log (W n z) ∂P) ≤ D) →
    (∫ z in A j \ A (j+1), Real.log (W (j+1) z) - Real.log (W (j+1+n) z) - D ∂P) ≤ 0 := by
  intro W A hD
  let k := j+1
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
  let X := fun i : LatticeSite d => fun y => normalizedPointToPlanePartitionFunction p ν β he
    (V y) k (k+n) (Nat.le_add_right _ _) i
  let c := ∫ z, Real.log (W n z) ∂P
  have hX : ∀ᵐ y ∂P, ∀ i, 0 < X i y ∧ X i y ≠ ⊤ :=
    ae_all_iff.mpr fun i => (weightFacts p ν β he P ω hi hl k (k+n)
      (Nat.le_add_right _ _) i).2.2.mono fun _ h => ⟨h.1, h.2.1.ne⟩
  have hshift i := expected_log_shift_eq p ν β he P ω hm hi hl k n i
  let f := fun ξ => Real.log (F k ξ) - Real.log (F (k+n) ξ) - D
  have hiF : Integrable (fun z => f (V z)) P := ((hL k).sub (hL (k+n))).sub (integrable_const D)
  have hiN : Integrable (fun a => Real.log (F (k+n) (R a))) (P.prod P) :=
    (hd.comp (hF (k+n)).log).integrable_iff.mp (hL _)
  have ha : ∀ z y, R (z,y) ∈ E j \ E k ↔ V z ∈ E j \ E k := by
    intro z y
    exact and_congr (hA j (Nat.le_succ j) z y) (not_congr (hA k le_rfl z y))
  refine le_trans (integrateFuture P V R hV hd (E j \ E k)
    ((aliveMeasurable hF _).diff (aliveMeasurable hF _)) ha f (fun _ => 0)
    (by unfold f; fun_prop) measurable_const hiF (integrable_const _) ?_) (by simp)
  filter_upwards [hfin k, hr (k+n), hiN.prod_right_ae] with z hz hy hiV
  refine ⟨fun _ => ?_, by simp⟩
  let r := fun i => normalizedPointToPointPartitionFunction p ν β he (V z) 0 k (Nat.zero_le _) 0 i
  have hpos : ∀ᵐ y ∂P, 0 < U (k+n) (R (z,y)) ∧ U (k+n) (R (z,y)) ≠ ⊤ :=
    hy.mono fun y h => ⟨(PredictiveOverlapAndSecondMoments.WposFinite p ν β he
      (R (z,y)) 0 (k+n) (Nat.zero_le _) 0).1, h⟩
  have heq (y) : U (k+n) (R (z,y)) = ∑' i, r i * X i y :=
    normalized_resample_concatenation p ν β he ω k n 0 (z,y)
  have hinner : Real.log (F k (V z)) + c ≤ ∫ y, Real.log (F (k+n) (R (z,y))) ∂P :=
    restartInner P r (U k (V z)) X (fun y => U (k+n) (R (z,y))) rfl
      ⟨hz.1, hz.2.ne⟩ hX hpos heq hiV (fun i => (hshift i).integrable_iff.mpr (hL n))
      c (fun i => (hshift i).integral_eq)
  change (∫ y, Real.log (F k (R (z,y))) - Real.log (F (k+n) (R (z,y))) - D ∂P) ≤ ∫ _ : Ω, (0 : ℝ) ∂P
  simp_rw [hpast k le_rfl z]
  have hsub : Integrable (fun y => Real.log (F k (V z)) - Real.log (F (k+n) (R (z,y)))) P :=
    (integrable_const _).sub hiV
  rw [integral_sub hsub (integrable_const D), integral_sub (integrable_const _) hiV,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_zero]
  change -c ≤ D at hD
  linarith only [hD,hinner]

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
