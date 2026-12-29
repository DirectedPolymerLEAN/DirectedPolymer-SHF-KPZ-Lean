/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.PolymerVisitProbability.
Original source fingerprint: bc57b892cbc3fb8b1593c59fa5ab65a7ba139120fb50d466a246f7b7bb3cf624.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PolymerPathProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- The visit probability at manuscript time k, under the horizon-N law. -/
noncomputable def polymerVisitProbability {d N : ℕ} (hd : 0 < d) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ N)
    (x : LatticeSite d) : ℝ :=
  ∑ s : WalkSteps d N,
    if walkPositionAt hd s k hk.2 = x then polymerPathProbability hd β ω N s else 0

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
