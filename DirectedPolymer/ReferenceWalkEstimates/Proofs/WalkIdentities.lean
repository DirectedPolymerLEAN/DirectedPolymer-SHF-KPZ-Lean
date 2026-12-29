module

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Endpoint probabilities expressed as sums of finite increment-sequence weights.
The append and endpoint-grouping identities are reused from the existing
finite-volume identity proofs; no support or moment restriction is imposed. -/

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
@[expose] public section

/-- The probability of a displacement after exactly `n` iid increments.
This is an auxiliary expression for the already-approved transition probability. -/
noncomputable def endpointProbability {d : ℕ+} (p : PMF (LatticeSite d))
    (n : ℕ) (z : LatticeSite d) : ℝ≥0∞ :=
  ∑' a : PathIncrements d n, if (∑ i : Fin n, a i) = z then
    referencePathProbability p a else 0

theorem transition_eq_endpointProbability {d : ℕ+} (p : PMF (LatticeSite d))
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) :
    referenceWalkTransitionProbability p m n hmn x y =
      endpointProbability p (n - m) (y - x) := by
  unfold referenceWalkTransitionProbability endpointProbability
  apply tsum_congr
  intro a
  rw [pathPosition_endpoint m n hmn x a]
  have h : x + ∑ i : Fin (n - m), a i = y ↔
      (∑ i : Fin (n - m), a i) = y - x := by
    simp only [eq_sub_iff_add_eq, add_comm]
  simp only [h]

theorem endpointProbability_zero {d : ℕ+} (p : PMF (LatticeSite d))
    (z : LatticeSite d) :
    endpointProbability p 0 z = if z = 0 then 1 else 0 := by
  simp [endpointProbability, referencePathProbability, eq_comm]

theorem endpointProbability_one {d : ℕ+} (p : PMF (LatticeSite d))
    (z : LatticeSite d) : endpointProbability p 1 z = p z := by
  unfold endpointProbability
  rw [← (Equiv.funUnique (Fin 1) (LatticeSite d)).symm.tsum_eq]
  simp [referencePathProbability]

theorem endpointProbability_total {d : ℕ+} (p : PMF (LatticeSite d))
    (n : ℕ) : (∑' z, endpointProbability p n z) = 1 := by
  unfold endpointProbability
  rw [ENNReal.tsum_comm]
  have h (a : PathIncrements d n) :
      (∑' z : LatticeSite d,
        if (∑ i : Fin n, a i) = z then referencePathProbability p a else 0) =
      referencePathProbability p a := by
    rw [tsum_eq_single (∑ i : Fin n, a i)]
    · simp only [ite_true]
    · intro z hz
      exact ite_eq_right (Ne.symm hz)
  simp_rw [h]
  exact referencePathProbability_total p n

theorem endpointProbability_le_one {d : ℕ+} (p : PMF (LatticeSite d))
    (n : ℕ) (z : LatticeSite d) : endpointProbability p n z ≤ 1 := by
  rw [← endpointProbability_total p n]
  exact ENNReal.le_tsum z

theorem endpointProbability_add {d : ℕ+} (p : PMF (LatticeSite d))
    (A B : ℕ) (y : LatticeSite d) :
    endpointProbability p (A + B) y =
      ∑' z : LatticeSite d,
        endpointProbability p A z * endpointProbability p B (y - z) := by
  change (∑' c : PathIncrements d (A+B),
      if (∑ i : Fin (A+B), c i) = y then referencePathProbability p c else 0) = _
  rw [tsum_increment_append]
  simp_rw [Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    referencePathProbability_append]
  calc
    _ = ∑' a : PathIncrements d A, referencePathProbability p a *
        endpointProbability p B (y - ∑ i : Fin A, a i) := by
      apply tsum_congr
      intro a
      unfold endpointProbability
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      have h : (∑ i : Fin A, a i) + (∑ j : Fin B, b j) = y ↔
          (∑ j : Fin B, b j) = y - ∑ i : Fin A, a i := by
        simp only [eq_sub_iff_add_eq, add_comm]
      simp only [h, mul_ite, mul_zero]
    _ = _ := tsum_group_endpoint (referencePathProbability p)
      (fun a : PathIncrements d A => ∑ i : Fin A, a i)
      (fun z => endpointProbability p B (y-z))

theorem transition_concatenation {d : ℕ+} (p : PMF (LatticeSite d))
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) (x y : LatticeSite d) :
    referenceWalkTransitionProbability p m n (hmk.trans hkn) x y =
      ∑' z : LatticeSite d, referenceWalkTransitionProbability p m k hmk x z *
        referenceWalkTransitionProbability p k n hkn z y := by
  simp_rw [transition_eq_endpointProbability]
  have hL : n-m = (k-m)+(n-k) := by omega
  rw [hL, endpointProbability_add]
  rw [← (Equiv.subRight x).tsum_eq]
  apply tsum_congr
  intro z
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]

theorem collision_eq_endpointProbability_square_sum {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) :
    referenceWalkCollisionProbability p n = ∑' z, (endpointProbability p n z)^2 := by
  rw [referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq]
  simp only [transition_eq_endpointProbability, Nat.sub_zero, sub_zero]

theorem collisionProbability_le_of_endpoint_le {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) (b : ℝ≥0∞)
    (h : ∀ z, endpointProbability p n z ≤ b) :
    referenceWalkCollisionProbability p n ≤ b := by
  rw [collision_eq_endpointProbability_square_sum]
  calc
    _ ≤ ∑' z : LatticeSite d, endpointProbability p n z * b := by
      apply ENNReal.tsum_le_tsum
      intro z
      rw [pow_two]
      exact mul_le_mul_right (h z) _
    _ = (∑' z, endpointProbability p n z) * b := ENNReal.tsum_mul_right
    _ = b := by rw [endpointProbability_total, one_mul]

theorem collisionProbability_le_one {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) :
    referenceWalkCollisionProbability p n ≤ 1 :=
  collisionProbability_le_of_endpoint_le p n 1 (endpointProbability_le_one p n)

theorem collisionGreen_pos {d : ℕ+} (p : PMF (LatticeSite d)) :
    0 < referenceWalkCollisionGreenFunction p := by
  obtain ⟨z,hz⟩ := p.support_nonempty
  have hp : 0 < p z := (p.apply_pos_iff z).2 hz
  have hcollision : 0 < referenceWalkCollisionProbability p 1 := by
    rw [collision_eq_endpointProbability_square_sum]
    apply lt_of_lt_of_le (ENNReal.pow_pos hp 2)
    simpa only [endpointProbability_one] using
      (ENNReal.le_tsum z (f := fun z => (endpointProbability p 1 z)^2))
  exact lt_of_lt_of_le hcollision (ENNReal.le_tsum
    (f := fun j : ℕ+ => referenceWalkCollisionProbability p (j : ℕ)) 1)

theorem simpleSymmetric_neg (d : ℕ+) (z : LatticeSite d) :
    simpleSymmetricStepDistribution d (-z) = simpleSymmetricStepDistribution d z := by
  change (if (∑ i : Fin (d : ℕ), ((-z) i).natAbs) = 1 then
      (((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹) else 0) =
    (if (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 then
      (((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹) else 0)
  simp only [Pi.neg_apply, Int.natAbs_neg]

theorem simpleSymmetric_single_mem_support (d : ℕ+) (i : Fin (d : ℕ))
    (b : Bool) :
    Pi.single i (if b then (1:ℤ) else -1) ∈
      (simpleSymmetricStepDistribution d).support := by
  rw [PMF.mem_support_iff]
  change (if (∑ j : Fin (d : ℕ),
      ((Pi.single i (if b then (1:ℤ) else -1) : LatticeSite d) j).natAbs) = 1 then
      (((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹) else 0) ≠ 0
  have hnorm : (∑ j : Fin (d : ℕ),
      ((Pi.single i (if b then (1:ℤ) else -1) : LatticeSite d) j).natAbs) = 1 := by
    cases b <;> simp [Pi.single_apply, apply_ite]
  simp only [hnorm, ite_true, ne_eq, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top,
    not_false_eq_true]

/-- The supported points `±e_i` have differences `2e_i`, so their affine span
has the full real dimension of the ambient lattice. -/
theorem simpleSymmetric_support_affine_dimension (d : ℕ+) :
    stepDistributionSupportAffineDimension (simpleSymmetricStepDistribution d) =
      (d : ℕ) := by
  let embed : LatticeSite d → Fin (d : ℕ) → ℝ := fun x i => (x i : ℝ)
  let S : AffineSubspace ℝ (Fin (d : ℕ) → ℝ) :=
    affineSpan ℝ (embed '' (simpleSymmetricStepDistribution d).support)
  have he (i : Fin (d : ℕ)) : Pi.single i (1:ℝ) ∈ S.direction := by
    have hplus : embed (Pi.single i (1:ℤ)) ∈ S :=
      mem_affineSpan ℝ ⟨Pi.single i (1:ℤ),
        by simpa using simpleSymmetric_single_mem_support d i true, rfl⟩
    have hminus : embed (Pi.single i (-1:ℤ)) ∈ S :=
      mem_affineSpan ℝ ⟨Pi.single i (-1:ℤ),
        by simpa using simpleSymmetric_single_mem_support d i false, rfl⟩
    have hv := AffineSubspace.vsub_mem_direction hplus hminus
    have hv' := S.direction.smul_mem ((2:ℝ)⁻¹) hv
    convert hv' using 1
    ext j
    by_cases hji : j = i
    · subst j
      norm_num [embed, Pi.single_apply, vsub_eq_sub]
    · simp [embed, Pi.single_apply, hji, vsub_eq_sub]
  have htop : S.direction = ⊤ := by
    apply top_le_iff.mp
    intro v _
    have hv : (∑ i : Fin (d : ℕ), (v i) • Pi.single i (1:ℝ)) ∈ S.direction :=
      Submodule.sum_mem _ (fun i _ => S.direction.smul_mem (v i) (he i))
    convert hv using 1
    ext j
    simp [Pi.single_apply]
  change Module.finrank ℝ S.direction = (d:ℕ)
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

theorem differenceStepDistribution_apply {d : ℕ+} (p : PMF (LatticeSite d))
    (z : LatticeSite d) :
    differenceStepDistribution p z = ∑' x : LatticeSite d, p x * p (x-z) := by
  unfold differenceStepDistribution
  rw [PMF.bind_apply]
  apply tsum_congr
  intro x
  congr 1
  rw [PMF.map_apply]
  have h (y : LatticeSite d) : z = x-y ↔ y = x-z := by
    constructor <;> intro heq
    · rw [eq_sub_iff_add_eq] at heq ⊢
      simpa only [add_comm] using heq
    · rw [eq_sub_iff_add_eq] at heq ⊢
      simpa only [add_comm] using heq
  simp_rw [h]
  simp only [tsum_ite_eq]

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
