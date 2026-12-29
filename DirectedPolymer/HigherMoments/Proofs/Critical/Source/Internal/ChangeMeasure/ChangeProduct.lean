/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.ChangeProduct.
Original source fingerprint: b960ec4f861d6bc57e5b36060c8d5faaf8386a1910bf3316581cfc93e65c6778.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.BlockTranslation

/-! The actual change weight is the product of the same first-block change
weight on exactly the selected physical blocks, with one common epsilon. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
public section

theorem change_weight_eq_product_extracted_blocks {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, k.val * L.val ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s I hI =
      ∏ j : I, walkPinningChangeWeight hd L K γ hγ hγ1
        (fun k : Fin L.val => s ⟨(j.val.val - 1) * L.val + k.val,
          step_index_in_complete_block L j.val (hI j.val j.property) k⟩) {1}
        (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; simp) := by
  unfold walkPinningChangeWeight
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fintype.prod_unique]
  change (if K < walkPinningBlockQuadraticForm hd L s j.val (hI j.val j.property)
    then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1) = _
  rw [walkPinningBlockQuadraticForm_eq_first_block hd L s j.val (hI j.val j.property)]
  have hdflt : (default : ↥({1} : Finset ℕ+)).val = 1 :=
    Finset.mem_singleton.mp (default : ↥({1} : Finset ℕ+)).property
  simp only [hdflt]

theorem change_weight_eq_product_singletons {d N : ℕ} (hd : 0 < d)
    (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, k.val * L.val ≤ N) :
    walkPinningChangeWeight hd L K γ hγ hγ1 s I hI =
      ∏ j : I, walkPinningChangeWeight hd L K γ hγ hγ1 s {j.val}
        (by intro k hk; have hk1 := Finset.mem_singleton.mp hk; subst k; exact hI j.val j.property) := by
  rw [change_weight_eq_product_extracted_blocks hd L K γ hγ hγ1 s I hI]
  apply Finset.prod_congr rfl
  intro j _
  exact (change_weight_singleton_eq_first_block hd L K γ hγ hγ1 s j.val
    (hI j.val j.property)).symm

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
