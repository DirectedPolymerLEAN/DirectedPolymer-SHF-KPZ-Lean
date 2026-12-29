module

public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! A finite collection of supported increments spans the affine directions.
The proof uses Mathlib's basis extraction from a spanning set; no moment
assumption on the increment law occurs. -/

open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section

@[expose] def latticeRealMap {d : ℕ+} : LatticeSite d →+ (Fin (d : ℕ) → ℝ) where
  toFun x i := (x i : ℝ)
  map_zero' := by ext i; simp only [Pi.zero_apply, Int.cast_zero]
  map_add' x y := by ext i; simp only [Pi.add_apply, Int.cast_add]

@[simp] theorem latticeRealMap_apply {d : ℕ+} (x : LatticeSite d) (i : Fin (d : ℕ)) :
    latticeRealMap x i = (x i : ℝ) := rfl

theorem latticeRealMap_injective {d : ℕ+} : Function.Injective (@latticeRealMap d) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i : ℝ) = (y i : ℝ) at hi
  exact_mod_cast hi

/-- The actual positive support contains enough increments relative to one
base increment to give every affine direction in the approved definition. -/
theorem exists_supported_independent_differences {d : ℕ+} (p : PMF (LatticeSite d)) :
    ∃ (a₀ : LatticeSite d) (a : Fin (stepDistributionSupportAffineDimension p) → LatticeSite d),
      a₀ ∈ p.support ∧ (∀ i, a i ∈ p.support) ∧
      LinearIndependent ℝ (fun i => latticeRealMap (a i - a₀)) := by
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  let s : Set (Fin (d : ℕ) → ℝ) :=
    (fun x : LatticeSite d => latticeRealMap x - latticeRealMap a₀) '' p.support
  have hspan : (affineSpan ℝ (latticeRealMap '' p.support)).direction = Submodule.span ℝ s := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem latticeRealMap ha₀)]
    simp only [Set.image_image, vsub_eq_sub]
    rfl
  have hk : Module.finrank ℝ (Submodule.span ℝ s) = stepDistributionSupportAffineDimension p := by
    unfold stepDistributionSupportAffineDimension
    rw [← hspan]
    rfl
  have hex : ∃ v : Fin (stepDistributionSupportAffineDimension p) → (Fin (d : ℕ) → ℝ),
      (∀ i, v i ∈ s) ∧
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ s ∧ LinearIndependent ℝ v := by
    rw [← hk]
    exact Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨v, hv, _, hli⟩ := hex
  choose a ha hEq using hv
  refine ⟨a₀, a, ha₀, ha, ?_⟩
  have heq : (fun i => latticeRealMap (a i - a₀)) = v := by
    funext i
    rw [map_sub]
    exact hEq i
  rw [heq]
  exact hli

@[expose] noncomputable def directionMap {d : ℕ+} {k : ℕ}
    (v : Fin k → LatticeSite d) : (Fin k → ℤ) →+ LatticeSite d :=
  (Fintype.linearCombination ℤ v).toAddMonoidHom

@[simp] theorem directionMap_apply {d : ℕ+} {k : ℕ}
    (v : Fin k → LatticeSite d) (c : Fin k → ℤ) :
    directionMap v c = ∑ i, c i • v i := rfl

@[simp] theorem directionMap_single {d : ℕ+} {k : ℕ}
    (v : Fin k → LatticeSite d) (i : Fin k) (a : ℤ) :
    directionMap v (Pi.single i a) = a • v i := by
  exact Fintype.linearCombination_apply_single ℤ v i a

theorem directionMap_injective {d : ℕ+} {k : ℕ} (v : Fin k → LatticeSite d)
    (h : LinearIndependent ℝ (fun i => latticeRealMap (v i))) :
    Function.Injective (directionMap v) := by
  intro a b hab
  have heq : Fintype.linearCombination ℝ (fun i => latticeRealMap (v i))
        (fun i => (a i : ℝ)) =
      Fintype.linearCombination ℝ (fun i => latticeRealMap (v i))
        (fun i => (b i : ℝ)) := by
    have hh := congrArg latticeRealMap hab
    simpa only [directionMap_apply, map_sum, map_zsmul, Fintype.linearCombination_apply,
      Int.cast_smul_eq_zsmul] using hh
  have hh := h.fintypeLinearCombination_injective heq
  funext i
  exact_mod_cast congrFun hh i

end
end DirectedPolymer.ReferenceWalkEstimates
