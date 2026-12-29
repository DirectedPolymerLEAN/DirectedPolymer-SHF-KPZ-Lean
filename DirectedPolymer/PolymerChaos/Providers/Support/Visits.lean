module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.PolymerChaos.Providers.Support.Weights
import Mathlib.Tactic
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι u uα uγ
namespace DirectedPolymer.Internal.PolymerChaos.Proofs
public section

open DirectedPolymer.Internal.SpatialMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PMF (LatticeSite d)} {m n : ℕ} {hmn : m ≤ n} {x y : LatticeSite d}
  {g : LatticeSite d → ℝ} {A : Finset (ℕ+ × LatticeSite d)}

theorem mem_arr (a : PathIncrements d (n - m)) (i : ℕ+ × LatticeSite d) :
    i ∈ pathArrivalSites m n hmn x a ↔
      m < i.1.val ∧ i.1.val ≤ n ∧ x + incrementPrefixSum a (i.1.val - m) = i.2 := by
  change i ∈ Finset.univ.image (pathArrival m n hmn x a) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    simp only [pathArrival, pathPosition_eq_incrementPrefixSum]
    change m < m+j.val+1 ∧ m+j.val+1 ≤ n ∧ _
    exact ⟨by omega, by omega, rfl⟩
  · rintro ⟨hl,hu,h⟩
    let j : Fin (n-m) := ⟨i.1.val-m-1, by omega⟩
    refine ⟨j, Finset.mem_univ _, Prod.ext (Subtype.ext ?_) ?_⟩
    · change m + j.val + 1 = i.1.val
      dsimp [j]
      omega
    · simp only [pathArrival, pathPosition_eq_incrementPrefixSum]
      rw [show m + j.val + 1 = i.1.val by dsimp [j]; omega]
      exact h

theorem arr_card (a : PathIncrements d (n - m)) :
    (pathArrivalSites m n hmn x a).card = n - m := by
  change (Finset.univ.image (pathArrival m n hmn x a)).card = _
  rw [Finset.card_image_of_injective _ (pathArrival_injective ..), Finset.card_univ, Fintype.card_fin]

theorem visit_supp (h : referenceWalkVisitWeight p m n hmn x g A ≠ 0) :
    (∀ i ∈ A, m < i.1.val ∧ i.1.val ≤ n) ∧ Set.InjOn Prod.fst (↑A : Set (ℕ+ × LatticeSite d)) := by
  have hex : ∃ a, A ⊆ pathArrivalSites m n hmn x a := by
    by_contra! hn
    exact h (by simp [referenceWalkVisitWeight,hn])
  obtain ⟨a,ha⟩ := hex
  have b (i) (hi : i ∈ A) := (mem_arr a i).mp (ha hi)
  refine ⟨fun i hi => ⟨(b i hi).1,(b i hi).2.1⟩,?_⟩
  intro i hi j hj he
  refine Prod.ext he ?_
  change i.1 = j.1 at he
  rw [← (b i hi).2.2, ← (b j hj).2.2,he]

theorem visit_bound (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|))
    (A : Finset (ℕ+ × LatticeSite d)) :
    |referenceWalkVisitWeight p m n hmn x g A| ≤ ∑' y, (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y| := by
  let f := fun a : PathIncrements d (n - m) => if A ⊆ pathArrivalSites m n hmn x a then
    (referencePathProbability p a).toReal * g (pathPosition m n x a ⟨n,hmn,le_rfl⟩) else 0
  have h := pay hg
  have hb (a) : ‖f a‖ ≤ (referencePathProbability p a).toReal *
      |g (pathPosition m n x a ⟨n,hmn,le_rfl⟩)| := by
    unfold f
    split
    · simp [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    · rw [norm_zero]; positivity
  have hs := (h.summable.of_norm_bounded hb).norm
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb h.summable)

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
