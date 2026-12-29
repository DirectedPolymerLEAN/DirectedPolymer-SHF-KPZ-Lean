module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.EndpointTails
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

open DirectedPolymer.Internal.ReferenceWalkEstimates
variable {d : ℕ+}

private theorem radii_add {k l t r : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (ht : 0 < t)
    (he : k + l = t) (hr : 0 ≤ r) :
    r * Real.sqrt (k / (2*t)) + r * Real.sqrt (l / (2*t)) ≤ r := by
  have hs : k / (2*t) + l / (2*t) = 1/2 := by
    rw [← add_div, he]
    field_simp
  have h₁ := Real.sq_sqrt (show 0 ≤ k / (2*t) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ l / (2*t) by positivity)
  have h : Real.sqrt (k / (2*t)) + Real.sqrt (l / (2*t)) ≤ 1 := by
    nlinarith only [hs,h₁,h₂,sq_nonneg (Real.sqrt (k / (2*t)) - Real.sqrt (l / (2*t)))]
  rw [← mul_add]
  exact mul_le_of_le_one_right hr h

private theorem scaled_tail (p : PMF (LatticeSite d)) (c : ℝ≥0) (hc : 0 < c)
    (hSub : ∀ b : Fin d.val,
      HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
    (k t : ℕ) (hk : 0 < k) (ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    (∑' z, {y | r * Real.sqrt ((k : ℝ) / (2*t)) ≤ ‖y‖}.indicator
        (endpointProbability p k) z) ≤
      ENNReal.ofReal (2 * (d.val : ℝ) * Real.exp (-(r^2) / (4 * (c : ℝ) * t))) := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have e : -((r * Real.sqrt ((k : ℝ) / (2*t))) ^ 2) / (2 * (c : ℝ) * k) =
      -(r^2) / (4 * (c : ℝ) * t) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [← e]
  exact endpoint_tail p c hc hSub k hk _ (by positivity)

private theorem scale_power {a C t k : ℝ} (ha : a ≤ 0) (hC : 0 < C)
    (ht : 0 < t) (hk : t ≤ 3 * k) :
    C * k ^ a ≤ max 1 (C / 3 ^ a) * t ^ a := by
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < t/3 by positivity)
    (show t/3 ≤ k by linarith only [hk]) ha
  rw [Real.div_rpow ht.le (by norm_num)] at h
  calc
    _ ≤ C * (t ^ a / 3 ^ a) := mul_le_mul_of_nonneg_left h hC.le
    _ = C / 3 ^ a * t ^ a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem one_step (p : PMF (LatticeSite d)) (c : ℝ≥0) (hc : 0 < c)
    (hSub : ∀ b : Fin d.val,
      HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
    (D a : ℝ) (hD : 1 ≤ D) (w : LatticeSite d) :
    endpointProbability p 1 w ≤ ENNReal.ofReal
      (4 * d.val * D * ((↑(1 : ℕ) : ℝ) ^ a) *
        Real.exp (-(‖w‖^2) / (4 * (c : ℝ) * (↑(1 : ℕ) : ℝ)))) := by
  let B := {y : LatticeSite d | ‖w‖ ≤ ‖y‖}
  have he : endpointProbability p 1 w = B.indicator (endpointProbability p 1) w :=
    (Set.indicator_of_mem (show w ∈ B from le_refl ‖w‖) _).symm
  rw [he]
  apply (ENNReal.le_tsum (f := B.indicator (endpointProbability p 1)) w).trans
  apply (endpoint_tail p c hc hSub 1 one_pos ‖w‖ (norm_nonneg w)).trans
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · nlinarith only [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) d.val),
      Nat.cast_nonneg (α := ℝ) d.val]
  · field_simp
    nlinarith only [sq_nonneg ‖w‖]

/-- The point bound fixes the constant before the choice of the common MGF
parameter. The tail thresholds balance the two durations, even for odd times. -/
theorem referenceWalkTransitionProbability_gaussian_upper : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℝ≥0) (hc : 0 < c)
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (m n : ℕ) (hmn : m < n) (x y : LatticeSite d),
      let t : ℝ := ((n - m : ℕ) : ℝ)
      let s := stepDistributionSupportAffineDimension p
      referenceWalkTransitionProbability p m n hmn.le x y ≤
        ENNReal.ofReal (C * Real.rpow t (-(s : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (4 * (c : ℝ) * t)))
) := by
  intro d p
  let s := stepDistributionSupportAffineDimension p
  let a := -(s : ℝ) / 2
  obtain ⟨C,hC,hU⟩ := referenceWalkTransitionProbability_upper p s le_rfl
  let D := max 1 (C / 3^a)
  have hD : 1 ≤ D := le_max_left _ _
  have hd : 0 < (d.val : ℝ) := by exact_mod_cast d.property
  refine ⟨4 * (d.val : ℝ) * D, by positivity, ?_⟩
  intro c hc hSub m n hmn x y
  let t := n-m
  let w := y-x
  have ht : 0 < t := Nat.sub_pos_of_lt hmn
  rw [transition_eq_endpointProbability]
  change endpointProbability p t w ≤ ENNReal.ofReal
    (4 * d.val * D * ((t : ℝ) ^ a) * Real.exp (-(‖w‖ ^ 2) / (4 * (c : ℝ) * t)))
  by_cases ht1 : t = 1
  · rw [ht1]
    exact one_step p c hc hSub D a hD w
  let k := t/2
  let l := t-k
  have hk : 0 < k := by dsimp [k]; omega
  have hl : 0 < l := by dsimp [l,k]; omega
  have he : k + l = t := by dsimp [l,k]; omega
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let U := D * (t : ℝ)^a
  let T := 2 * (d.val : ℝ) * Real.exp (-(‖w‖^2) / (4 * (c : ℝ) * t))
  have hu (j : ℕ) (hj : 0 < j) (hj' : t ≤ 3*j) (z : LatticeSite d) :
      endpointProbability p j z ≤ ENNReal.ofReal U := by
    have h := hU 0 j hj.le hj 0 z
    rw [transition_eq_endpointProbability, sub_zero, Nat.sub_zero] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (scale_power (a := a)
      (by dsimp [a]; exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))
      hC ht' (show (t : ℝ) ≤ 3 * j by exact_mod_cast hj')))
  have hv := radii_add (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) l)
    ht' (by exact_mod_cast he) (norm_nonneg w)
  have bound := split_convolution p k l w _ _ hv (ENNReal.ofReal U) (ENNReal.ofReal T)
    (hu k hk (by unfold k; omega)) (hu l hl (by unfold l k; omega))
    (scaled_tail p c hc hSub k t hk ht ‖w‖ (norm_nonneg _))
    (scaled_tail p c hc hSub l t hl ht ‖w‖ (norm_nonneg _))
  rw [he] at bound
  apply bound.trans
  have hT : 0 ≤ T := by unfold T; positivity
  have hU' : 0 ≤ U := by unfold U; positivity
  rw [← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_add (mul_nonneg hT hU') (mul_nonneg hT hU')]
  apply le_of_eq
  apply congrArg ENNReal.ofReal
  unfold U T
  ring

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
