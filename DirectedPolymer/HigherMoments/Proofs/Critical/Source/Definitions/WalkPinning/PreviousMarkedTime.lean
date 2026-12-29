/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.PreviousMarkedTime.
Original source fingerprint: afb0d1243b970bab716bb4da06e300b9c68f1d0ff6e9f4539b39976cc87cf6ef.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] def walkPinningPreviousMarkedTime {N : ℕ}
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (k : ↥(Finset.Icc (1 : ℕ) N)) : Fin (N + 1) :=
  ⟨(A.filter (fun j => j.val < k.val)).sup (fun j => j.val),
    Nat.lt_succ_of_le (Finset.sup_le (fun j _ => (Finset.mem_Icc.mp j.property).2))⟩
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
