/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.PartitionFunction.
Original source fingerprint: 23abf608553969dad313299af94660986ad1e830375784f93c9779cdbedcc15e.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PolymerPathWeight

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- The point-to-plane partition function from the origin. -/
noncomputable def partitionFunction {d : ℕ} (hd : 0 < d) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  (∑ s : WalkSteps d N, polymerPathWeight hd β ω s) / (2 * (d : ℝ)) ^ N

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
