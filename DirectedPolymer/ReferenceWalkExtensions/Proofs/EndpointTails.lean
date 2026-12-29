module

public import DirectedPolymer.ReferenceWalk.Estimates
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import DirectedPolymer.WalkBounds
public import DirectedPolymer.CoarseGraining.Proofs.CellExpectation
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

open DirectedPolymer.Internal.ReferenceWalkEstimates
open DirectedPolymer.Internal.CoarseGraining.Proofs
variable {d : ℕ+}

/-- Translate the endpoint event formula to the displacement kernel. -/
theorem mass_on_set (p : PMF (LatticeSite d)) (n : ℕ) (B : Set (LatticeSite d)) :
    (∑' z : ↥B, endpointProbability p n z.val) =
      (Measure.pi (fun _ : Fin n => p.toMeasure))
        {a | (∑ i : Fin n, a i) ∈ B} := by
  have he := endpoint_event p n 0 B
  simp only [transition_eq_endpointProbability, Nat.sub_zero, sub_zero] at he
  rw [he]
  have endpos (a : PathIncrements d (n-0)) :
      pathPosition 0 n 0 a ⟨n,Nat.zero_le _,le_rfl⟩ = ∑ i : Fin n, a i := by
    have h (i : Fin n) : i.val + 1 ≤ n := by omega
    simp only [pathPosition, h, ite_true, zero_add]
    rfl
  simp only [endpos]

/-- The radius tail in the endpoint law is controlled by the fixed-time theorem. -/
theorem endpoint_tail (p : PMF (LatticeSite d)) (c : ℝ≥0) (hc : 0 < c)
    (hSub : ∀ b : Fin d.val,
      HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    (∑' z, {y : LatticeSite d | r ≤ ‖y‖}.indicator (endpointProbability p n) z) ≤
      ENNReal.ofReal (2 * (d.val : ℝ) * Real.exp (-(r^2) / (2 * (c : ℝ) * n))) := by
  let i : Set.Icc 0 n := ⟨0,le_rfl,Nat.zero_le _⟩
  let j : Set.Icc 0 n := ⟨n,Nat.zero_le _,le_rfl⟩
  let B := {y : LatticeSite d | r ≤ ‖y‖}
  have he := endpoint_event p n 0 B
  simp only [transition_eq_endpointProbability, Nat.sub_zero, sub_zero] at he
  rw [← tsum_subtype, he, ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have h := referenceWalk_displacement_le_of_subgaussian p c hc hSub 0 n 0 i j hn r hr
  apply le_trans _ h
  refine measureReal_mono ?_
  intro a ha
  change r ≤ ‖pathPosition 0 n 0 a j - pathPosition 0 n 0 a i‖
  rw [show pathPosition 0 n 0 a i = 0 by simp [i, pathPosition],sub_zero]
  exact ha

/-- In each convolution term at least one factor belongs to its radius tail. -/
theorem split_convolution (p : PMF (LatticeSite d)) (k l : ℕ) (w : LatticeSite d)
    (u v : ℝ) (huv : u + v ≤ ‖w‖)
    (D T : ℝ≥0∞)
    (hk : ∀ z, endpointProbability p k z ≤ D)
    (hl : ∀ z, endpointProbability p l z ≤ D)
    (htk : (∑' z, {y | u ≤ ‖y‖}.indicator (endpointProbability p k) z) ≤ T)
    (htl : (∑' z, {y | v ≤ ‖y‖}.indicator (endpointProbability p l) z) ≤ T) :
    endpointProbability p (k+l) w ≤ T * D + T * D := by
  let F := {y | u ≤ ‖y‖}.indicator (endpointProbability p k)
  let G := {y | v ≤ ‖y‖}.indicator (endpointProbability p l)
  rw [endpointProbability_add]
  calc
    _ ≤ ∑' z, (F z * D + G (w-z) * D) := by
      refine ENNReal.tsum_le_tsum fun z => ?_
      by_cases h : u ≤ ‖z‖
      · apply le_add_right
        rw [show F z = endpointProbability p k z from Set.indicator_of_mem (show z ∈ {y | u ≤ ‖y‖} from h) _]
        exact mul_le_mul_right (hl _) _
      · have hv : v ≤ ‖w-z‖ := by
          have htri : ‖w‖ ≤ ‖w-z‖ + ‖z‖ := by
            simpa only [sub_add_cancel] using norm_add_le (w-z) z
          linarith only [huv,htri,h]
        apply le_add_left
        rw [show G (w-z) = endpointProbability p l (w-z) from Set.indicator_of_mem (show w-z ∈ {y | v ≤ ‖y‖} from hv) _,
          mul_comm (endpointProbability p k z)]
        exact mul_le_mul_right (hk _) _
    _ ≤ _ := by
      have hG : (∑' z, G (w-z)) = ∑' z, G z := (Equiv.subLeft w).tsum_eq G
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hG]
      exact add_le_add (mul_le_mul_left htk D) (mul_le_mul_left htl D)

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
