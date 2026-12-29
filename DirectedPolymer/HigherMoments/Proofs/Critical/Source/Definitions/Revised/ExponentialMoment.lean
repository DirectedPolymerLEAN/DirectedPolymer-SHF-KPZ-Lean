/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.ExponentialMoment.
Original source fingerprint: 6c7761e3cf0e38a3597255b4a34f9487d3d1422f28eea5a952cc8bf906fb790d.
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

/-- The exponential moment, including a possible infinite value. -/
noncomputable def exponentialMoment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp ((β : ℝ) * x)) ∂ν

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
