/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.PathIntervalOverlap.
Original source fingerprint: 5ef1b1f131d175e50a335a87bcf5fa7a8a9f3527cab9ba6ff96ef6f2fdf8967e.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- Two-path overlap on the manuscript interval [a,b], with 1 ≤ a ≤ b ≤ N. -/
noncomputable def pathIntervalOverlap {d N : ℕ} (hd : 0 < d)
    (s t : WalkSteps d N) (a b : ℕ) (_ha : 1 ≤ a) (_hab : a ≤ b)
    (hb : b ≤ N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    if walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb) =
        walkPositionAt hd t k.val ((Finset.mem_Icc.mp k.property).2.trans hb)
    then (1 : ℝ) else 0) / ((Finset.Icc a b).card : ℝ)

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
