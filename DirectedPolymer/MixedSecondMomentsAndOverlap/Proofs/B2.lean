module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.CommonDuration
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.B1
public import DirectedPolymer.SharpSecondMoments
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

theorem doubleIf (u : Prop) [Decidable u] (f : u → u → ℝ≥0∞) :
    (if h : u then if h' : u then f h h' else 0 else 0) =
      if h : u then f h h else 0 := by
  by_cases h : u <;> simp [h]

theorem countLe {d : ℕ+} (n : ℕ) (a b : PathIncrements d n) :
    pathCollisionLocalTime n a b ≤ n := by
  unfold pathCollisionLocalTime
  rw [Finset.sum_boole, Nat.cast_id]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun j => pathPosition 0 n 0 a ⟨j.val+1, Nat.zero_le _, j.isLt⟩ =
      pathPosition 0 n 0 b ⟨j.val+1, Nat.zero_le _, j.isLt⟩)

theorem pairBounds {α : Type*} (q : PMF α) (f : α → α → ℝ≥0∞) (K : ℝ≥0∞)
    (hf : ∀ s t, 1 ≤ f s t ∧ f s t ≤ K) :
    1 ≤ ∑' s, ∑' t, q s * q t * f s t ∧
    (∑' s, ∑' t, q s * q t * f s t) ≤ K := by
  constructor
  · exact (probPairOne q q).symm.le.trans (ENNReal.tsum_le_tsum fun s =>
      ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hf s t).1 _)
  · have h : (∑' s, ∑' t, q s * q t * K) = K := by
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, one_mul]
    exact le_trans (ENNReal.tsum_le_tsum fun s =>
      ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hf s t).2 _) h.le

theorem normalizedPointToPlane_weighted_collision_exponential_moment_iSup : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (a : ℝ) (ha : 0 ≤ a),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let U : ℝ → ℕ → Ω → ℝ≥0∞ := fun t n η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 n (Nat.zero_le _) x ≠ ∞ then
      polymerPairExpectation p (w η) 0 n n (Nat.zero_le _) (Nat.zero_le _) x x hf hf
        (fun s s' => ENNReal.ofReal (Real.exp (t * (pathCollisionLocalTime n s s' : ℝ))))
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let M : ℕ → ℝ≥0∞ := fun n => ∫⁻ η, (W n η) ^ 2 * U a n η ∂P
  (∀ᵐ η ∂P, ∀ n, 0 < W n η ∧ W n η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 n (Nat.zero_le _) x ≠ ∞ ∧
    1 ≤ U a n η ∧ U a n η ≤ ENNReal.ofReal (Real.exp (a * (n : ℝ)))) ∧
  (∀ n, AEMeasurable (U a n) P) ∧
  (∀ n, M n = ∑' s : PathIncrements d n, ∑' s' : PathIncrements d n,
    referencePathProbability p s * referencePathProbability p s' *
      (1 + χa) ^ pathCollisionLocalTime n s s') ∧
  Monotone M ∧ (⨆ n, M n) = (1 - χa * G)⁻¹
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl x a ha W w U χ G χa M
  let V (n : ℕ) := ∑' s : PathIncrements d n, ∑' s' : PathIncrements d n,
    referencePathProbability p s * referencePathProbability p s' *
      (1 + χa) ^ pathCollisionLocalTime n s s'
  have ht : 1 + χa = (1 + χ) * ENNReal.ofReal (Real.exp a) :=
    add_tsub_cancel_of_le ((expTilt a ha).trans (le_mul_of_one_le_left bot_le le_self_add))
  have hu (n : ℕ) : AEMeasurable (U a n) P ∧ M n = V n := by
    obtain ⟨_, hm, h⟩ := normalizedPointToPlane_mul_polymerPairExpectation_lintegral
      p ν β he P ω hi hl 0 n n (Nat.zero_le _) (Nat.zero_le _) x x
      (fun s t => ENNReal.ofReal (Real.exp (a * (pathCollisionLocalTime n s t : ℝ))))
    simp only [doubleIf, Nat.sub_zero] at hm h
    refine ⟨hm, ?_⟩
    unfold M
    simp_rw [pow_two]
    refine h.trans ?_
    apply tsum_congr
    intro s
    apply tsum_congr
    intro t
    rw [(referenceWalkCollisionProbabilityFromSites_identities_and_bound p x x n).2.2.2.2.2,
      ht, mul_pow, mul_comm a, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    unfold χ
    ac_rfl
  refine ⟨ae_all_iff.mpr ?_, fun n => (hu n).1, fun n => (hu n).2, ?_⟩
  · intro n
    filter_upwards [(weightFacts p ν β he P ω hi hl 0 n (Nat.zero_le _) x).2.2] with η hη
    refine ⟨hη.1, hη.2.1, hη.2.2, ?_⟩
    unfold U
    rw [dite_eq_left hη.2.2, polymerPairExpectation]
    apply pairBounds
    intro s t
    exact ⟨expTilt _ (by positivity), ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast countLe n s t) ha))⟩
  · have hv : M = V := funext fun n => (hu n).2
    rw [hv]
    exact referenceWalk_collision_moment_monotone_and_iSup p χa

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
