module
public import DirectedPolymer.Spine.Proofs.BlockConditional
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import DirectedPolymer.WalkBounds.Proofs.Simple
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.WalkBounds.Proofs
public section
open DirectedPolymer.Internal.Spine.Proofs

variable {d : ℕ+} {m n r s : ℕ}

/-- Positions relative to the left observation time count just the next steps. -/
theorem relative_position (x : LatticeSite d) (a : PathIncrements d (n - m))
    (i k : Set.Icc m n) (hs : i.val + s ≤ n)
    (hik : i.val ≤ k.val) (hk : k.val ≤ i.val + s) :
    pathPosition m n x a k - pathPosition m n x a i =
      ∑ t : Fin s, if t.val < k.val - i.val then a (stepIndex i.property.1 hs t) else 0 := by
  have hmi := i.property.1
  have h := position_shift x a i.property.1 hs (k.val - i.val) (by omega)
  have e : (⟨i.val + (k.val - i.val), by omega, by omega⟩ : Set.Icc m n) = k :=
    Subtype.ext (by dsimp; omega)
  rw [e] at h
  rw [h, add_sub_cancel_left]
  simp only [pathPosition, zero_add, Nat.succ_le_iff, steps]
  rfl

theorem window_independent {E : Type} [MeasurableSpace E] (p : PMF (LatticeSite d))
    (hmr : m ≤ r) (hrs : r + s ≤ n) (f : LatticeSite d → E) :
    iIndepFun (fun t : Fin s => fun a : PathIncrements d (n-m) =>
      f (a (stepIndex hmr hrs t))) (Measure.pi (fun _ => p.toMeasure)) := by
  have hinj : Function.Injective (stepIndex hmr hrs) := by
    intro i j h
    have h' := congrArg Fin.val h
    simp only [stepIndex, Nat.add_left_cancel_iff] at h'
    exact Fin.ext h'
  exact (iIndepFun_pi (μ := fun _ : Fin (n-m) => p.toMeasure)
    (X := fun _ => f) (fun _ => (measurable_of_countable _).aemeasurable)).precomp hinj

theorem referenceWalk_displacement_le_of_subgaussian : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | r ≤ ‖pathPosition m n x a j - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * (c : ℝ) * ((j.val - i.val : ℕ) : ℝ)))
) := by
  intro d p c hc hSub m n x i j hij r hr
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  let s := j.val - i.val
  have hjn := j.property.2
  have hs : i.val + s ≤ n := by dsimp [s]; omega
  let S (b : Fin d.val) (a : PathIncrements d (n-m)) :=
    ∑ t : Fin s, (a (stepIndex i.property.1 hs t) b : ℝ)
  have sg (b : Fin d.val) : HasSubgaussianMGF (S b) (∑ _ : Fin s, c) μ := by
    have ind := window_independent p i.property.1 hs (fun z => (z b : ℝ))
    refine HasSubgaussianMGF.sum_of_iIndepFun ind (c := fun _ => c) ?_
    intro t _
    have hp := measurePreserving_eval (fun _ : Fin (n-m) => p.toMeasure)
      (stepIndex i.property.1 hs t)
    exact HasSubgaussianMGF.of_map (X := fun z : LatticeSite d => (z b : ℝ))
      hp.measurable.aemeasurable (hp.map_eq.symm ▸ hSub b)
  let E (b : Fin d.val) := {a | r ≤ S b a} ∪ {a | r ≤ -S b a}
  have cover : {a | r ≤ ‖pathPosition m n x a j - pathPosition m n x a i‖} ⊆
      ⋃ b, E b := by
    intro a ha
    let : Nonempty (Fin d.val) := ⟨⟨0,d.property⟩⟩
    obtain ⟨b, hb⟩ := (IsGreatest.pi_norm
      (pathPosition m n x a j - pathPosition m n x a i)).1
    change r ≤ ‖pathPosition m n x a j - pathPosition m n x a i‖ at ha
    rw [← hb] at ha
    change r ≤ ‖(pathPosition m n x a j - pathPosition m n x a i) b‖ at ha
    rw [Int.norm_eq_abs, relative_position x a i j hs hij.le (by dsimp [s]; omega)] at ha
    have he : (↑((∑ t : Fin s, if t.val < j.val - i.val then
        a (stepIndex i.property.1 hs t) else 0) b) : ℝ) = S b a := by
      have hlt (t : Fin s) : t.val < j.val - i.val := t.isLt
      simp only [hlt, ite_true, Finset.sum_apply, Int.cast_sum, S]
    rw [he] at ha
    exact Set.mem_iUnion.mpr ⟨b, le_abs.mp ha⟩
  apply le_trans (measureReal_mono (μ := μ) cover)
  apply le_trans (measureReal_iUnion_fintype_le E)
  calc
    _ ≤ ∑ _ : Fin d.val, (2 * Real.exp (-(r ^ 2) / (2 * ((∑ _ : Fin s, c : ℝ≥0) : ℝ)))) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [two_mul]
      exact (measureReal_union_le _ _).trans
        (add_le_add ((sg b).measure_ge_le hr) ((sg b).neg.measure_ge_le hr))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, s]
      rw [mul_comm (2 : ℝ) (d.val : ℝ), mul_assoc (d.val : ℝ), mul_assoc (2 : ℝ),
        mul_comm ((j.val - i.val : ℕ) : ℝ) (c : ℝ)]

theorem referenceWalk_displacement_simpleSymmetric_le_exp : (
∀ (d : ℕ+)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => (simpleSymmetricStepDistribution d).toMeasure)
  μ.real {a | r ≤ ‖pathPosition m n x a j - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * ((j.val - i.val : ℕ) : ℝ)))
) := by
  intro d m n x i j hij r hr
  simpa only [NNReal.coe_one, mul_one] using
    referenceWalk_displacement_le_of_subgaussian (simpleSymmetricStepDistribution d)
      1 zero_lt_one (simpleSymmetricStepDistribution_hasSubgaussianMGF d) m n x i j hij r hr

end
end DirectedPolymer.Internal.WalkBounds.Proofs
