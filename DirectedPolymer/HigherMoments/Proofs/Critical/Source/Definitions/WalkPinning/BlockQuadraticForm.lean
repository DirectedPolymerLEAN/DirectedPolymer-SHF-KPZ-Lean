/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.BlockQuadraticForm.
Original source fingerprint: 13b0f9d148e1fc5c811b2e781fed254f392ecf3615d4083065f2d75512126ad2.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ChangeMatrixEntry
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningBlockQuadraticForm {d N : ℕ}
    (hd : 0 < d) (L : ℕ+) (s : WalkSteps d N) (k : ℕ+)
    (hk : (k : ℕ) * (L : ℕ) ≤ N) : ℝ :=
  let time (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) : Fin (N + 1) :=
    ⟨((k : ℕ) - 1) * (L : ℕ) + i.val,
      Nat.lt_succ_of_le (calc
        _ ≤ ((k : ℕ) - 1) * (L : ℕ) + (L : ℕ) :=
          Nat.add_le_add_left (Finset.mem_Icc.mp i.property).2 _
        _ = (((k : ℕ) - 1) + 1) * (L : ℕ) := by
          rw [Nat.add_mul, one_mul]
        _ = (k : ℕ) * (L : ℕ) :=
          congrArg (fun a : ℕ => a * (L : ℕ))
            (Nat.sub_add_cancel (show (1 : ℕ) ≤ (k : ℕ) from k.property))
        _ ≤ N := hk)⟩
  let increment (i : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) (r : Fin d) : ℝ :=
    ((walkPositionAt hd s (time i).val (Nat.le_of_lt_succ (time i).isLt) r -
      walkPositionAt hd s ((time i).val - 1)
        ((Nat.sub_le (time i).val 1).trans (Nat.le_of_lt_succ (time i).isLt)) r : ℤ) : ℝ)
  show ℝ from -(∑ i : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
    ∑ j : ↥(Finset.Icc (1 : ℕ) (L : ℕ)),
      walkPinningChangeMatrixEntry L i j * ∑ r : Fin d, increment i r * increment j r)
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
