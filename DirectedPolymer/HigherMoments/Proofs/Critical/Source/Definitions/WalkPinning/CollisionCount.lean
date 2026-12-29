/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.CollisionCount.
Original source fingerprint: fd401706e2a6011510120437b4b3028a10dbc71907b9ede3b3ed73f75861b760.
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

@[expose] noncomputable def walkCollisionCount {d N : ℕ} (hd : 0 < d)
    (s t : WalkSteps d N) : ℕ :=
  ∑ k : ↥(Finset.Icc (1 : ℕ) N),
    if walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 =
        walkPositionAt hd t k.val (Finset.mem_Icc.mp k.property).2
      then 1 else 0

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
