module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitRestore
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open PredictiveOverlapAndSecondMoments OverlapAndLayerRemoval.Proofs FreeEnergy

set_option maxHeartbeats 720000 in
/-- Conditional estimate on the product space obtained by resampling
exactly the sites at the given time. -/
theorem visit_resampled_row {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (k : ℕ+) (N : ℕ)
    (h : (k : ℕ) ≤ N) (L : ℝ) (hL : 0 < L) (η : Ω) :
    let Y := fun r => (normalizedDisorderWeight ν β hExp r).val
    let a := ∫ r, max 0 (Y r - 1) ∂ν
    let F := fun j => ω j η
    let T := fun ξ j => resample {j : ℕ+ × LatticeSite d | j.1 = k} ω j (η,ξ)
    let W := fun n f => normalizedPointToPlanePartitionFunction p ν β hExp f 0 n (Nat.zero_le _) x
    let U := pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp F) k) 0 N (Nat.zero_le _) x
    let J := fun ξ => (W N (T ξ)).toReal * visitSup p β x k N h (T ξ)
    0 < a → U ≠ ∞ → (∀ᵐ ξ ∂P, W N (T ξ) ≠ ∞) → Integrable J P →
    (∫ ξ, J ξ ∂P) ≤ (L / a) *
      (∫ ξ, |(W N (T ξ)).toReal - (W ((k:ℕ)-1) (T ξ)).toReal| ∂P) +
        U.toReal * ∫ r in {r | L < Y r}, Y r ∂ν := by
  intro Y a F T W U J ha hu hf hj
  let w := weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp F) k
  let π := polymerVisitProbability p w 0 N (Nat.zero_le _) x hu ⟨k,Nat.zero_le _,h⟩
  have ht (ξ) (j : ℕ+ × LatticeSite d) (h' : j.1 ≠ k) : T ξ j = F j := by
    simp [T,resample,h',F]
  have he (ξ) : W ((k:ℕ)-1) (T ξ) = W ((k:ℕ)-1) F := by
    apply (normalized_partitionFunctions_congr_on p ν β hExp (T ξ) F
      0 ((k:ℕ)-1) (Nat.zero_le _) ?_ x).2
    intro j _ h'
    apply ht
    intro hj'
    rw [hj'] at h'
    exact (Nat.not_le.mpr (Nat.sub_lt k.property zero_lt_one)) h'
  let ρ := fun i => ω (k,i)
  have hρ : iIndepFun ρ P := iIndepFun.precomp (g := fun i : LatticeSite d => (k,i)) (fun _ _ he =>
    congrArg Prod.snd he) hi
  have hY : Measurable Y := by unfold Y normalizedDisorderWeight; fun_prop
  obtain ⟨hYI,hY1⟩ := (normalizedDisorderWeight_mean_one ν β hExp).2
  obtain ⟨hs,h1,hp⟩ := polymerVisitProbability_normalization_and_bounds p w
    0 N (Nat.zero_le _) x hu ⟨k,Nat.zero_le _,h⟩
  simp_rw [he]
  refine visit_on_layer (Y := Y) (π := π) (W := fun ξ => (W N (T ξ)).toReal)
    hρ (fun _ => hl _) (fun i => (hp i).1) (hs.hasSum_iff.mpr h1) (fun _ => Subtype.property _)
    hY hYI hY1 ha hj ENNReal.toReal_nonneg hL _ ?_
  filter_upwards [hf] with ξ hξ
  have hr := visit_restored_sup p ν β hExp x k N h F (T ξ) (ht ξ) hu hξ
  have ht' (i) : T ξ (k,i) = ρ i ξ := by simp [T,resample,ρ]
  dsimp only at hr
  simp_rw [ht'] at hr
  exact hr

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
