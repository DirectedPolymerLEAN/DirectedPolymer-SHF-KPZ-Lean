/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.AnnealedFreeEnergy.
Original source fingerprint: 9408565b1fce43807929350f58e0e652801ac08c03000c6a9a5f73e46cfbc399.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.ExponentialMoment

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- The annealed free energy, including a possible infinite value. -/
noncomputable def annealedFreeEnergy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) : EReal :=
  ENNReal.log (exponentialMoment ν β)

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
