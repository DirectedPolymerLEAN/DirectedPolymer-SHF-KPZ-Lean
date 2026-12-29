module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.EndpointTails
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Probability.Moments.Variance
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelSupportGeometry
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

open DirectedPolymer.Internal.ReferenceWalkEstimates
variable {d : ℕ+}

open DirectedPolymer.ReferenceWalkEstimates

private theorem supported_path {p : PMF (LatticeSite d)} {n : ℕ} {z : LatticeSite d}
    (hz : endpointProbability p n z ≠ 0) :
    ∃ a : PathIncrements d n, (∑ i, a i) = z ∧ ∀ i, a i ∈ p.support := by
  by_contra! h
  apply hz
  unfold endpointProbability
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  split
  · next he =>
      obtain ⟨i, hi⟩ := h a he
      unfold referencePathProbability
      exact Finset.prod_eq_zero (Finset.mem_univ i) (not_ne_iff.mp hi)
  · rfl

/-- Two positive-mass endpoints at the same time have difference in the
direction space of the one-step law. This also handles nonzero drift. -/
private theorem endpoint_difference {p : PMF (LatticeSite d)} {n : ℕ} {z w : LatticeSite d}
    (hz : endpointProbability p n z ≠ 0) (hw : endpointProbability p n w ≠ 0) :
    latticeRealMap z - latticeRealMap w ∈
      (affineSpan ℝ (latticeRealMap '' p.support)).direction := by
  obtain ⟨a, rfl, ha⟩ := supported_path hz
  obtain ⟨b, rfl, hb⟩ := supported_path hw
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  have hmem (x : LatticeSite d) (hx : x ∈ p.support) :
      latticeRealMap x ∈ affineSpan ℝ (latticeRealMap '' p.support) :=
    subset_affineSpan ℝ _ (Set.mem_image_of_mem _ hx)
  exact AffineSubspace.vsub_mem_direction (hmem _ (ha i)) (hmem _ (hb i))

/-- Choose independent coordinate restrictions spanning the coordinate
functionals. Equal projections imply equality throughout each translate. -/
private theorem coordinates (V : Submodule ℝ (Fin d.val → ℝ)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Fin d.val),
      Fintype.card ι ≤ Module.finrank ℝ V ∧
        ∀ v : V, (∀ i, v.val (f i) = 0) → v.val = 0 := by
  let L (b : Fin d.val) : Module.Dual ℝ V :=
    (LinearMap.proj b : (Fin d.val → ℝ) →ₗ[ℝ] ℝ).comp V.subtype
  obtain ⟨ι,f,hf,hspan,hlin⟩ := exists_linearIndependent' ℝ L
  let _ := Fintype.ofInjective f hf
  refine ⟨ι,inferInstance,f,?_,?_⟩
  · exact hlin.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq
  intro v h
  funext b
  have hm : L b ∈ Submodule.span ℝ (Set.range (L ∘ f)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self b)
  change L b v = 0
  refine Submodule.span_induction (p := fun g _ => g v = 0) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i,rfl⟩
    exact h i
  · rfl
  · intro _ _ _ _ hx hy
    rw [LinearMap.add_apply, hx, hy, zero_add]
  · intro a _ _ hx
    rw [LinearMap.smul_apply, hx, smul_zero]

private theorem interval_card (u R : ℝ) (hR : 0 ≤ R) :
    ((Finset.Icc ⌈u-R⌉ ⌊u+R⌋).card : ℝ) ≤ 2 * R + 1 := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊u+R⌋ + 1 - ⌈u-R⌉
  · have eq : (((⌊u+R⌋ + 1 - ⌈u-R⌉).toNat : ℕ) : ℝ) =
        (⌊u+R⌋ : ℝ) + 1 - ⌈u-R⌉ := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_sub, Int.cast_add, Int.cast_one]
    rw [eq]
    linarith only [Int.floor_le (u+R), Int.le_ceil (u-R)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]
    positivity

theorem count_endpoints {p : PMF (LatticeSite d)} {n : ℕ}
    (B : Set (LatticeSite d)) (hpos : ∀ x ∈ B, endpointProbability p n x ≠ 0)
    (u : Fin d.val → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hin : ∀ x ∈ B, ∀ b, |(x b : ℝ) - u b| ≤ R) :
    ∃ _ : Fintype ↥B, (Fintype.card ↥B : ℝ) ≤
      (2 * R + 1) ^ stepDistributionSupportAffineDimension p := by
  let V := (affineSpan ℝ (latticeRealMap '' p.support)).direction
  obtain ⟨ι,inst,f,hcard,hsep⟩ := coordinates V
  have hdim : Fintype.card ι ≤ stepDistributionSupportAffineDimension p := hcard
  let I (i : ι) : Finset ℤ := Finset.Icc ⌈u (f i) - R⌉ ⌊u (f i) + R⌋
  have hm (x : ↥B) (i : ι) : x.val (f i) ∈ I i := by
    unfold I
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    rcases abs_le.mp (hin x.val x.property (f i)) with ⟨hl,hr⟩
    constructor <;> linarith only [hl,hr]
  let F (x : ↥B) (i : ι) : ↥(I i) := ⟨x.val (f i),hm x i⟩
  have hf : Function.Injective F := by
    intro x y hxy
    have hv : latticeRealMap x.val - latticeRealMap y.val ∈ V :=
      endpoint_difference (hpos _ x.property) (hpos _ y.property)
    apply Subtype.ext
    apply latticeRealMap_injective
    apply sub_eq_zero.mp
    apply hsep ⟨_,hv⟩
    intro i
    have h : x.val (f i) = y.val (f i) := congrArg Subtype.val (congrFun hxy i)
    change (x.val (f i) : ℝ) - (y.val (f i) : ℝ) = 0
    rw [h,sub_self]
  let _ := Fintype.ofInjective F hf
  refine ⟨inferInstance, ?_⟩
  calc
    _ ≤ (Fintype.card ((i : ι) → ↥(I i)) : ℝ) :=
      Nat.cast_le.mpr (Fintype.card_le_of_injective F hf)
    _ = ∏ i : ι, ((I i).card : ℝ) := by
      rw [Fintype.card_pi, Nat.cast_prod]
      simp only [Fintype.card_coe]
    _ ≤ ∏ _ : ι, (2 * R + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => interval_card _ _ hR)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_right₀ (by linarith) hdim

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
