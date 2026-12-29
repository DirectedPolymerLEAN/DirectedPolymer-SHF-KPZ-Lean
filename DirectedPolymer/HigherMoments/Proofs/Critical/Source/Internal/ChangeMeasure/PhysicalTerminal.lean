/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.PhysicalTerminal.
Original source fingerprint: a8658382494e1601457d6adad7860cfe31864d605fb0f7be00e4c8b5fbc18017.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.EndpointPatternGeometry
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.TerminalPatterns

/-! The original full-horizon mark is exactly the final coordinate's right
endpoint, for any strictly increasing family of positive physical labels. -/
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
public section

theorem physical_terminal_mem_iff {n : ℕ} (L : ℕ+)
    (ν : Fin (n + 1) → ℕ+) (hν : StrictMono ν)
    (A : Fin (n + 1) → Finset ℕ)
    (hA : ∀ j, A j ⊆ Finset.Icc (((ν j).val - 1) * L.val + 1) ((ν j).val * L.val)) :
    (ν (Fin.last n)).val * L.val ∈ Finset.univ.biUnion A ↔
      ∀ j, if j = Fin.last n then (ν j).val * L.val ∈ A j else True := by
  have hb : ∀ i, i ≠ Fin.last n → (ν (Fin.last n)).val * L.val ∉ A i := by
    intro i hi hmem
    have hi' : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
    have hlabels : (ν i).val < (ν (Fin.last n)).val := hν hi'
    have hright := Nat.mul_lt_mul_of_pos_right hlabels L.pos
    exact (not_le_of_gt hright) (Finset.mem_Icc.mp (hA i hmem)).2
  rw [terminal_mem_biUnion_iff A (Fin.last n) _ hb]
  constructor
  · intro h j
    by_cases hj : j = Fin.last n
    · subst j
      simpa only [ite_true] using h
    · simp only [hj, ite_false]
  · intro h
    simpa only [ite_true] using h (Fin.last n)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
