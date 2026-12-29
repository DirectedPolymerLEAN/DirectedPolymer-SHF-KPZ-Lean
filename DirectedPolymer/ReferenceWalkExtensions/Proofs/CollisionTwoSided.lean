module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.EndpointCount
public import DirectedPolymer.ReferenceWalkExtensions.Proofs.CenteredCube
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

open DirectedPolymer.Internal.ReferenceWalkEstimates
variable {d : ℕ+}

private theorem restrict_to_support (f : LatticeSite d → ℝ≥0∞) (B : Set (LatticeSite d)) :
    (∑' x : ↥B, f x.val) = ∑' x : ↥{x | x ∈ B ∧ f x ≠ 0}, f x.val := by
  rw [tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro x
  by_cases h : f x = 0
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- The collision probability dominates the sum of squares on any finite set. -/
private theorem collision_cauchy (p : PMF (LatticeSite d)) (n : ℕ)
    (B : Set (LatticeSite d)) [Fintype B]
    (hB : 3 / 4 ≤ (∑' z : ↥B, endpointProbability p n z.val).toReal) :
    (3 / 4 : ℝ)^2 ≤ (Fintype.card ↥B : ℝ) *
      (referenceWalkCollisionProbability p n).toReal := by
  let f := endpointProbability p n
  have hf (z : LatticeSite d) : f z ≠ ∞ :=
    ne_of_lt ((endpointProbability_le_one p n z).trans_lt ENNReal.one_lt_top)
  have hq := ne_of_lt ((collisionProbability_le_one p n).trans_lt ENNReal.one_lt_top)
  have hs : (∑' z : ↥B, (f z.val)^2) ≤ referenceWalkCollisionProbability p n := by
    rw [collision_eq_endpointProbability_square_sum]
    rw [tsum_subtype (f := fun z => (f z)^2)]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hsq := ENNReal.toReal_mono hq hs
  rw [tsum_fintype, ENNReal.toReal_sum (fun z _ => ENNReal.pow_ne_top (hf z.val))] at hsq
  simp only [ENNReal.toReal_pow] at hsq
  rw [tsum_fintype, ENNReal.toReal_sum (fun z _ => hf z.val)] at hB
  apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/4) hB 2).trans
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ↥B => (1 : ℝ)) (fun z => (f z.val).toReal)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

private theorem scale_count (n : ℕ+) (M : ℝ) (s : ℕ) :
    (2 * (2 * Real.sqrt ((n : ℝ) * M)) + 1)^s ≤
      (4 * Real.sqrt M + 1)^s * ((n : ℝ) ^ ((s : ℝ) / 2)) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn
  have he : ((n : ℝ) ^ ((s : ℝ) / 2)) = (Real.sqrt (n : ℝ)) ^ s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn0]
    congr 1
    ring
  rw [he, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [Real.sqrt_mul hn0]
  linarith only [hs]

private theorem lower_algebra (n : ℕ+) (M : ℝ) (s : ℕ) (q : ℝ)
    (h : (3/4 : ℝ)^2 ≤ (4 * Real.sqrt M + 1)^s * ((n : ℝ) ^ ((s : ℝ) / 2)) * q) :
    9 / (16 * (4 * Real.sqrt M + 1)^s) * ((n : ℝ) ^ (-(s : ℝ) / 2)) ≤ q := by
  have hn : 0 < (n : ℝ) := by positivity
  rw [neg_div, Real.rpow_neg hn.le, ← div_eq_mul_inv]
  field_simp
  linarith only [h]

/-- Use only the affine support dimension to count the sites carrying at
least three quarters of the mass. The upper bound uses no moment assumption. -/
theorem referenceWalkCollisionProbability_two_sided_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let s := stepDistributionSupportAffineDimension p
  let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+,
    let a := Real.rpow (n : ℝ) (-(s : ℝ) / 2)
    let q := referenceWalkCollisionProbability p (n : ℕ)
    ENNReal.ofReal ((9 / (16 * (4 * Real.sqrt M + 1) ^ s)) * a) ≤ q ∧
      q ≤ ENNReal.ofReal (C * a)
) := by
  intro d p hL2 s M
  obtain ⟨C,hC,hU⟩ := referenceWalkTransitionProbability_upper p s le_rfl
  refine ⟨C,hC,?_⟩
  intro n a q
  constructor
  · obtain ⟨u,hb⟩ := centered_cube p hL2 n.val
    let R := 2 * Real.sqrt ((n : ℝ) * M)
    let B := {z : LatticeSite d | ∀ b, |(z b : ℝ) - u b| ≤ R}
    let F := {z | z ∈ B ∧ endpointProbability p n.val z ≠ 0}
    have hf : 3 / 4 ≤ (∑' z : ↥F, endpointProbability p n.val z.val).toReal := by
      rw [show (∑' z : ↥F, endpointProbability p n.val z.val) =
          ∑' z : ↥B, endpointProbability p n.val z.val from
        (restrict_to_support (endpointProbability p n.val) B).symm]
      exact hb
    obtain ⟨inst,hcard⟩ := count_endpoints (p := p) (n := n.val) F
      (fun _ hz => hz.2) u R (by unfold R; positivity) (fun _ hz => hz.1)
    have hq : q ≠ ∞ :=
      ne_of_lt ((collisionProbability_le_one p n.val).trans_lt ENNReal.one_lt_top)
    rw [ENNReal.ofReal_le_iff_le_toReal hq]
    apply lower_algebra n M s
    exact (collision_cauchy p n.val F hf).trans
      (mul_le_mul_of_nonneg_right (hcard.trans (scale_count n M s)) ENNReal.toReal_nonneg)
  · apply collisionProbability_le_of_endpoint_le
    intro z
    have h := hU 0 n.val (Nat.zero_le _) n.property 0 z
    rw [transition_eq_endpointProbability, Nat.sub_zero, sub_zero] at h
    exact h

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
