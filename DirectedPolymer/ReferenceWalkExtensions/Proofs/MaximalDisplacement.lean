module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.FirstCrossing
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

open DirectedPolymer.Internal.Spine.Proofs
open DirectedPolymer.Internal.WalkBounds.Proofs

/-- Apply the scalar estimate to both signs of each coordinate in the window. -/
theorem referenceWalk_maximal_displacement_le_of_subgaussian : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    r ≤ ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * (c : ℝ) * ((j.val - i.val : ℕ) : ℝ)))
) := by
  intro d p c hc hSub m n x i j hij r hr
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  let s := j.val - i.val
  have hjn := j.property.2
  have hs : i.val + s ≤ n := by dsimp [s]; omega
  let X (f : LatticeSite d → ℝ) (t : Fin s) (a : PathIncrements d (n-m)) :=
    f (a (stepIndex i.property.1 hs t))
  let F (f : LatticeSite d → ℝ) := {a | ∃ k ≤ s,
    r ≤ ∑ t : Fin s, if t.val < k then X f t a else 0}
  have bound (f : LatticeSite d → ℝ) (hf : HasSubgaussianMGF f c p.toMeasure) :
      μ.real (F f) ≤ Real.exp (-(r^2) / (2 * (c : ℝ) * s)) := by
    refine signed_max μ (X f) (window_independent p i.property.1 hs f)
      c hc ?_ (Nat.sub_pos_of_lt hij) r hr
    intro t
    have hp := measurePreserving_eval (fun _ : Fin (n-m) => p.toMeasure)
      (stepIndex i.property.1 hs t)
    exact HasSubgaussianMGF.of_map (X := f)
      hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf)
  let coord (b : Fin d.val) (z : LatticeSite d) : ℝ := z b
  let E (b : Fin d.val) := F (coord b) ∪ F (-coord b)
  have cover : {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
      r ≤ ‖pathPosition m n x a k - pathPosition m n x a i‖} ⊆ ⋃ b, E b := by
    rintro a ⟨k,hik,hkj,ha⟩
    let : Nonempty (Fin d.val) := ⟨⟨0,d.property⟩⟩
    obtain ⟨b,hb⟩ := (IsGreatest.pi_norm
      (pathPosition m n x a k - pathPosition m n x a i)).1
    rw [← hb] at ha
    change r ≤ ‖(pathPosition m n x a k - pathPosition m n x a i) b‖ at ha
    rw [Int.norm_eq_abs, relative_position x a i k hs hik (by dsimp [s]; omega)] at ha
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, Int.cast_sum, Int.cast_ite,
      Int.cast_zero] at ha
    apply Set.mem_iUnion.mpr
    refine ⟨b, ?_⟩
    have hk : k.val - i.val ≤ s := Nat.sub_le_sub_right hkj _
    rcases le_abs.mp ha with h|h
    · exact Or.inl ⟨_,hk,h⟩
    · right
      refine ⟨_,hk,?_⟩
      rw [← Finset.sum_neg_distrib] at h
      apply h.trans
      apply le_of_eq
      refine Finset.sum_congr rfl fun t _ => ?_
      split
      · rfl
      · exact neg_zero
  apply le_trans (measureReal_mono (μ := μ) cover)
  apply le_trans (measureReal_iUnion_fintype_le E)
  calc
    _ ≤ ∑ _ : Fin d.val, (2 * Real.exp (-(r^2) / (2 * (c : ℝ) * s))) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [two_mul]
      exact (measureReal_union_le _ _).trans
        (add_le_add (bound (coord b) (hSub b)) (bound (-coord b) (hSub b).neg))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_left_comm (d.val : ℝ) 2, ← mul_assoc]

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
