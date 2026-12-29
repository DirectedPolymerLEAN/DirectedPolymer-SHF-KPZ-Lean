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
public import DirectedPolymer.WalkBounds.Proofs.Displacement
public import DirectedPolymer.WalkBounds.Proofs.Maximal
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.WalkBounds.Proofs
public section
open DirectedPolymer.Internal.Spine.Proofs

/-- Embed a lattice increment into Euclidean space, retaining its coordinates. -/
noncomputable def vector {d : ℕ+} (z : LatticeSite d) : EuclideanSpace ℝ (Fin d.val) :=
  WithLp.toLp 2 (fun b => (z b : ℝ))

theorem vector_sq {d : ℕ+} (z : LatticeSite d) :
    ‖vector z‖ ^ 2 = ∑ b : Fin d.val, (z b : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vector, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

theorem vector_prefix {d : ℕ+} {s : ℕ} (a : Fin s → LatticeSite d) (k : ℕ) :
    ‖∑ t : Fin s, if t.val < k then a t else 0‖ ≤
      ‖∑ t : Fin s, if t.val < k then vector (a t) else 0‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d.val => ℝ) b
  apply le_trans _ (PiLp.norm_apply_le _ b)
  change _ ≤ ‖L (∑ t : Fin s, if t.val < k then vector (a t) else 0)‖
  rw [Int.norm_eq_abs, Finset.sum_apply, Int.cast_sum, map_sum, Real.norm_eq_abs]
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rfl
  · simp

theorem referenceWalk_maximal_displacement_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hMean : ∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0)
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) / C ^ 2
) := by
  intro d p hMean hL2 m n x i j hij C hC
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  let s := j.val - i.val
  have hjn := j.property.2
  have hs : i.val + s ≤ n := by dsimp [s]; omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast Nat.sub_pos_of_lt hij
  let ev (t : Fin s) (a : PathIncrements d (n-m)) := a (stepIndex i.property.1 hs t)
  let X (t : Fin s) := vector ∘ ev t
  have hp (t : Fin s) : MeasurePreserving (ev t) μ p.toMeasure :=
    measurePreserving_eval (fun _ : Fin (n-m) => p.toMeasure) _
  have hind : iIndepFun X μ := window_independent p i.property.1 hs vector
  have hl : MemLp (vector (d := d)) 2 p.toMeasure := by
    rw [memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable]
    simp only [vector_sq]
    exact integrable_finsetSum Finset.univ fun b _ => (hL2 b).integrable_sq
  have hX (t : Fin s) : MemLp (X t) 2 μ := hl.comp_measurePreserving (hp t)
  have transfer (t : Fin s) (f : LatticeSite d → ℝ) :
      (∫ a, f (ev t a) ∂μ) = ∫ z, f z ∂p.toMeasure := by
    rw [← (hp t).map_eq, integral_map (hp t).measurable.aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
  have centered (t : Fin s) : (∫ a, X t a ∂μ) = 0 := by
    apply PiLp.ext
    intro b
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d.val => ℝ) b
    change L (∫ a, X t a ∂μ) = 0
    rw [← L.integral_comp_comm ((hX t).integrable (by norm_num))]
    exact (transfer t (fun z => (z b : ℝ))).trans (hMean b)
  have hmax := kolmogorov_maximal_inequality μ X hind hX centered
    (C * Real.sqrt (s : ℝ)) (mul_pos hC (Real.sqrt_pos.2 hs0))
  apply le_trans _ (hmax.trans _)
  · refine measureReal_mono ?_
    rintro a ⟨k, hik, hkj, hd⟩
    refine ⟨k.val - i.val, Nat.sub_le_sub_right hkj _, hd.trans ?_⟩
    rw [relative_position x a i k hs hik (by dsimp [s]; omega)]
    exact vector_prefix (fun t => ev t a) _
  · have hsecond (t : Fin s) : (∫ a, ‖X t a‖ ^ 2 ∂μ) =
        ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure := by
      simp only [X, Function.comp_apply, vector_sq]
      exact transfer t (fun z => ∑ b : Fin d.val, (z b : ℝ) ^ 2)
    simp only [hsecond, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_pow, Real.sq_sqrt hs0.le]
    exact le_of_eq (by field_simp)

theorem referenceWalk_displacement_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hMean : ∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0)
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a |
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a j - pathPosition m n x a i‖} ≤
    (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) / C ^ 2
) := by
  intro d p hMean hL2 m n x i j hij C hC
  apply le_trans _ (referenceWalk_maximal_displacement_le p hMean hL2 m n x i j hij C hC)
  exact measureReal_mono fun a ha => ⟨j,hij.le,le_rfl,ha⟩

theorem referenceWalk_maximal_displacement_simpleSymmetric_le : (
∀ (d : ℕ+)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => (simpleSymmetricStepDistribution d).toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    1 / C ^ 2
) := by
  intro d m n x i j hij C hC
  obtain ⟨hm,hl,hv⟩ := simpleSymmetricStepDistribution_mean_and_second_moment d
  have h := referenceWalk_maximal_displacement_le (simpleSymmetricStepDistribution d)
    hm hl m n x i j hij C hC
  rw [hv] at h
  exact h

theorem referenceWalk_displacement_simpleSymmetric_le : (
∀ (d : ℕ+)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (C : ℝ) (hC : 0 < C),
  let μ := Measure.pi (fun _ : Fin (n - m) => (simpleSymmetricStepDistribution d).toMeasure)
  μ.real {a |
    C * Real.sqrt ((j.val - i.val : ℕ) : ℝ) ≤
      ‖pathPosition m n x a j - pathPosition m n x a i‖} ≤
    1 / C ^ 2
) := by
  intro d m n x i j hij C hC
  obtain ⟨hm,hl,hv⟩ := simpleSymmetricStepDistribution_mean_and_second_moment d
  have h := referenceWalk_displacement_le (simpleSymmetricStepDistribution d)
    hm hl m n x i j hij C hC
  rw [hv] at h
  exact h

end
end DirectedPolymer.Internal.WalkBounds.Proofs
