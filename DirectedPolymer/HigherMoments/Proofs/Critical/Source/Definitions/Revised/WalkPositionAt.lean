/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.WalkPositionAt.
Original source fingerprint: 81d01972994b7ac2b25958ecdc93c7c500d4561e8465f4573fae1420a30f6b06.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs


open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- The walk position S_k at actual manuscript time k, including S_0 = 0. -/
def walkPositionAt {d N : ℕ} (_hd : 0 < d) (s : WalkSteps d N)
    (k : ℕ) (_hk : k ≤ N) : LatticeSite d :=
  fun i => ∑ j : Fin N,
    if j.val < k ∧ (s j).1 = i then (if (s j).2 then (1 : ℤ) else -1) else 0

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
