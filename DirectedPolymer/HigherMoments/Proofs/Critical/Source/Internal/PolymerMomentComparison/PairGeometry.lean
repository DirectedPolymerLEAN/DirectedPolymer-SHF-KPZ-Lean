/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PairGeometry.
Original source fingerprint: a5403021c956fb1a506588e49201314c676c401eb43bdb3b769dec7eb3b96f60.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

/-! Injective time labels separate every pair of coordinates at different times;
a finite product of meeting factors is a power of the meeting count. -/

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
public section

theorem separated_pair_coordinates {I J X : Type*}
    (time : I → J) (ht : Function.Injective time) (f g : I → X) :
    ∀ i j, i ≠ j →
      (time i, f i) ≠ (time j, f j) ∧
      (time i, f i) ≠ (time j, g j) ∧
      (time i, g i) ≠ (time j, f j) ∧
      (time i, g i) ≠ (time j, g j) := by
  intro i j hij
  have hne (x y : X) : (time i, x) ≠ (time j, y) := by
    intro h
    exact hij (ht (congrArg Prod.fst h))
  exact ⟨hne _ _, hne _ _, hne _ _, hne _ _⟩

theorem prod_meeting_factors {I : Type*} (p : I → Prop) [DecidablePred p]
    (a : ℝ) (s : Finset I) :
    (∏ i ∈ s, if p i then a else 1) =
      a ^ (∑ i ∈ s, if p i then 1 else 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, pow_add]
    rw [ih]
    by_cases hp : p i
    · simp only [ite_eq_left hp, pow_one]
    · simp only [ite_eq_right hp, pow_zero, one_mul]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
