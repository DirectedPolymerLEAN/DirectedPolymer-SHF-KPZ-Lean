module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Past
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
public section

open FreeEnergy

set_option maxHeartbeats 1300000 in
theorem one_step {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (Y : ℝ → ℝ) (hY : ∀ r, Y r = (normalizedDisorderWeight ν β hExp r).val)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (k : ℕ) (c C : ℝ)
    (hstep : ∀ (π : LatticeSite d → ℝ), (∀ i, 0 ≤ π i) → HasSum π 1 →
      let Z := fun η => ∑' i, π i * Y (ω (⟨k+1,Nat.succ_pos k⟩,i) η)
      c * (∑' i, π i ^ 2) ≤ -(∫ η, Real.log (Z η) ∂P) ∧
        -(∫ η, Real.log (Z η) ∂P) ≤ C * ∑' i, π i ^ 2) :
    let W := fun (n : ℕ) (ξ : ℕ+ × LatticeSite d → ℝ) =>
      normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 n (Nat.zero_le n) x
    let I : Ω → ℝ := fun η =>
      let w := gibbsFactor β (fun j => ω j η)
      if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
        predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
      else 0
    let A := fun n => ∫ η, Real.log (W n (fun j => ω j η)).toReal ∂P
    Integrable I P ∧ c * (∫ η, I η ∂P) ≤ A k - A (k+1) ∧
      A k - A (k+1) ≤ C * ∫ η, I η ∂P := by
  intro W I A
  obtain ⟨v,hv,hvi,hvl,hvω⟩ := exists_measurable_iid_version P ν ω hl hi
  let V := fun η j => v j η
  let S := {j : ℕ+ × LatticeSite d | k < j.1.val}
  let R := fun z j => resample S v j z
  have he : IdentDistrib V R P (P.prod P) := identDistrib_resample S hv hvi
  let L := fun n ξ => Real.log (W n ξ).toReal
  have hm (n) : Measurable (W n) :=
    (normalized_partitionFunctions_measurable p ν β hExp
      (fun j (ξ : (ℕ+ × LatticeSite d) → ℝ) => ξ j) 0 n (Nat.zero_le n)
      (fun j _ _ => measurable_pi_apply j) x).2
  have hD (n) : IdentDistrib (fun η => L n (V η)) (fun z => L n (R z)) P (P.prod P) :=
    he.comp (hm n).ennreal_toReal.log
  have hF (n) : ∀ᵐ η ∂P, W n (V η) ≠ ∞ :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P v hv hvi hvl
      0 n (Nat.zero_le _) x).2.2
  have hG : ∀ᵐ η ∂P, ∀ᵐ ξ ∂P, W (k+1) (R (η,ξ)) ≠ ∞ := by
    apply Measure.ae_ae_of_ae_prod (p := fun z => W (k+1) (R z) ≠ ∞)
    exact (he.comp (hm (k+1))).ae_snd (p := fun r => r ≠ ∞)
      (measurableSet_singleton _).compl (hF _)
  have hA (n) : A n = ∫ z, L n (R z) ∂P.prod P := by
    refine Eq.trans ?_ (hD n).integral_eq
    apply integral_congr_ae
    filter_upwards [hvω] with η hη
    exact congrArg (L n) (funext hη)
  have hint (n) : Integrable (fun z => L n (R z)) (P.prod P) :=
    (hD n).integrable_iff.mp ((DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
      p ν β hExp hAbs P v hvl hvi).2 x n)
  let D := fun z => L k (R z) - L (k+1) (R z)
  let T := fun η => ∫ ξ, D (η,ξ) ∂P
  have hd : Integrable D (P.prod P) := (hint k).sub (hint (k+1))
  have ht : Integrable T P := hd.integral_prod_left
  have ha : A k - A (k+1) = ∫ η, T η ∂P := by
    rw [hA,hA,← integral_sub (hint k) (hint (k+1))]
    exact integral_prod D hd
  have hI : Integrable I P := by
    refine (overlap_integrable p ν β hExp P v hv x k (hF k)).congr ?_
    filter_upwards [hvω] with η hη
    dsimp only [I]
    rw [show (fun j => ω j η) = (fun j => v j η) from funext hη]
  have hle : ∀ᵐ η ∂P, c * I η ≤ T η ∧ T η ≤ C * I η := by
    filter_upwards [hF k,hG,hvω] with η hf hg hvη
    have hu := (WposFinite p ν β hExp (V η) 0 k (Nat.zero_le _) x).2.mp hf
    let π := predictiveEndpointProbability p (gibbsFactor β (V η)) 0 (k+1) (Nat.succ_pos _) x hu
    have hI' : I η = ∑' i, π i ^ 2 := by
      dsimp only [I]
      rw [show (fun j => ω j η) = V η from funext hvη, dite_eq_left hu]
      rfl
    have hT : T η = -(∫ ξ, Real.log (∑' i, π i * Y (ω (⟨k+1,Nat.succ_pos k⟩,i) ξ)) ∂P) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hg,hvω] with ξ hξ heq
      have H (j : ℕ+ × LatticeSite d) (_ : 0 < j.1.val) (hj : j.1.val ≤ k) :
          V η j = R (η,ξ) j := by
        simp only [V,R,resample,S,Set.mem_ofPred_eq,ite_eq_right (not_lt.mpr hj)]
      refine (log_ratio_past p ν β hExp Y hY x k (V η) (R (η,ξ)) H hu hξ).trans ?_
      congr 2
      apply tsum_congr
      intro i
      simp [π,R,S,resample,heq]
    obtain ⟨hs,hp,_⟩ := predictiveEndpointProbability_normalization_and_overlap_bounds
      p (gibbsFactor β (V η)) 0 (k+1) (Nat.succ_pos _) x hu
    rw [hI',hT]
    exact hstep π (fun i => (hp i).1) hs
  rw [ha, ← integral_const_mul, ← integral_const_mul]
  exact ⟨hI,integral_mono_ae (hI.const_mul _) ht (hle.mono fun _ h => h.1),
    integral_mono_ae ht (hI.const_mul _) (hle.mono fun _ h => h.2)⟩

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments
