module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentTail
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentTransfer
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossSup
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let ξ := fun η j => ω j η
  let v := fun (N k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    if hk : k.val ≤ N.val then
      if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k.val, Nat.zero_le _, hk⟩ y
      else 0
    else 0
  let vLimit := fun (k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    (infiniteVolumePolymerTransitionProbability p ν β hExp (ξ η) 0 k (Nat.zero_le _) x y).toReal
  let late := fun (m : ℕ) (N : ℕ+) (η : Ω) =>
    ∑ k ∈ Finset.Ico m N.val, ∑' y,
      ENNReal.ofReal ((v N ⟨k+1, Nat.succ_pos k⟩ η y) ^ 2)
  let W := fun (N : ℕ+) (η : Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) 0 N (Nat.zero_le _) x
  let WLimit := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  let tailMean := fun (m : ℕ) =>
    ∫⁻ η, (WLimit η)^2 * (∑' k : ℕ+, if m < k.val then
      ∑' y, ENNReal.ofReal ((vLimit k η y)^2) else 0) ∂P
  (∀ m : ℕ, (⨆ N : ℕ+, ∫⁻ η, (W N η)^2 * late m N η ∂P) = tailMean m ∧
    tailMean m = (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹ *
      (∑' k : ℕ+, if m < k.val then
        ∑' y, ∫⁻ η, (normalizedPointToPointPartitionFunction p ν β hExp (ξ η)
          0 k (Nat.zero_le _) x y)^2 ∂P else 0) ∧
    tailMean m < ∞) ∧
  Tendsto tailMean atTop (𝓝 0)
) := by
  intro d p ν hν β e hg hs Ω mΩ P hP ω hi hl x ξ v vLimit late W WLimit tailMean
  let a (k : ℕ) := (∑' y, ∫⁻ η,
        (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
          0 k (Nat.zero_le _) x y)^2 ∂P)
  let M (n : ℕ) := ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β e
    (ξ η) 0 n (Nat.zero_le _) x)^2 ∂P
  let L := (1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹
  have hL : Monotone M ∧ (⨆ n, M n) = L := by
    have h := normalizedPointToPlane_second_moment_limit_and_criterion p ν β e P ω hi hl 0 x
    simpa only [Nat.zero_add, M, ξ, L] using And.intro h.1 h.2.1
  have hf := finite_total_moment a _ _ hg (ReferenceWalkEstimates.collisionGreen_pos p) hs
    (total_point_moment_ae p ν β e P ω hi hl x hs)
  have ht (m : ℕ) : tailMean m =
      L * (∑' k : ℕ+, if m < k.val then a k.val else 0) := by
    let f (k : ℕ+) (η : Ω) := (WLimit η)^2 * (if m < k.val then
      ∑' y, ENNReal.ofReal ((vLimit k η y)^2) else 0)
    have hh (k : ℕ+) : AEMeasurable (f k) P ∧
        (∫⁻ η, f k η ∂P) = L * (if m < k.val then a k.val else 0) := by
      by_cases hk : m < k.val
      · simp only [f, hk, ite_true, mul_comm L]
        exact infinite_time_moment_ae p ν β e P ω hi hl x hs k.val
      · simp only [f, hk, ite_false, mul_zero, lintegral_zero]
        exact ⟨aemeasurable_const, trivial⟩
    unfold tailMean
    simp_rw [← ENNReal.tsum_mul_left]
    exact (lintegral_tsum (f := f) (fun k => (hh k).1)).trans (tsum_congr fun k => (hh k).2)
  have hn (m : ℕ) (N : ℕ+) :
      (∫⁻ η, (W N η)^2 * late m N η ∂P) =
        ∑ j ∈ Finset.Ico m N.val, a (j+1) * M (N.val-(j+1)) := by
    let f (j : ℕ) (η : Ω) := (W N η)^2 * ∑' y,
      ENNReal.ofReal ((v N ⟨j+1, Nat.succ_pos j⟩ η y)^2)
    have hh (j : ℕ) (hj : j ∈ Finset.Ico m N.val) :
        AEMeasurable (f j) P ∧ (∫⁻ η, f j η ∂P) = a (j+1) * M (N.val-(j+1)) := by
      have hk : j+1 ≤ N.val := (Finset.mem_Ico.mp hj).2
      have hv (η : Ω) (y : LatticeSite d) :
          v N ⟨j+1, Nat.succ_pos j⟩ η y =
            (if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N
                (Nat.zero_le _) x ≠ ∞ then
              polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
                ⟨j+1, Nat.zero_le _, hk⟩ y else 0) := by
        unfold v
        split
        · rfl
        · rename_i bad
          exact (bad hk).elim
      simp only [f, hv]
      exact finite_time_moment_ae p ν β e P ω hi hl x (j+1) N.val hk
    unfold late
    simp_rw [Finset.mul_sum]
    exact (lintegral_finsetSum' _ (f := f) (fun j hj => (hh j hj).1)).trans
      (Finset.sum_congr rfl fun j hj => (hh j hj).2)
  constructor
  · intro m
    refine ⟨(iSup_congr (hn m)).trans ((meeting_tail_sup m a M hL.1 L hL.2).trans
      (ht m).symm), ht m, ?_⟩
    rw [ht m]
    exact ENNReal.mul_lt_top hf.1 (lt_of_le_of_lt
      (ENNReal.tsum_le_tsum fun k => by split <;> simp) hf.2)
  · have hv := vanishing_moment_tail a hf.2
    rw [funext ht]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hv (Or.inr hf.1.ne)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
