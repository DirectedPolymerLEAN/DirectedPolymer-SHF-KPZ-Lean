/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.PolymerPathProbability.
Original source fingerprint: 8180b76068e9f737c19f2386e1f56370effb2530a0ed2b61ed1a03a0e4856074.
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

/-- The Gibbs probability of one finite path. -/
noncomputable def polymerPathProbability {d : ℕ} (hd : 0 < d) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (s : WalkSteps d N) : ℝ :=
  polymerPathWeight hd β ω s / ∑ t : WalkSteps d N, polymerPathWeight hd β ω t

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
