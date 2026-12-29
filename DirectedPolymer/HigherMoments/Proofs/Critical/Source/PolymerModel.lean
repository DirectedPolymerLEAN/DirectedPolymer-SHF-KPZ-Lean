/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.PolymerModel.
Original source fingerprint: 477cf0b18510e40e351a40e2b05bef4917f27eb937bbf1f935dba59198bf7ba9.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

abbrev LatticeSite (d : ℕ) := Fin d → ℤ

abbrev WalkSteps (d N : ℕ) := Fin N → Fin d × Bool

abbrev AdmissibleTemperature (ν : Measure ℝ) [IsProbabilityMeasure ν] :=
  {β : ℝ // 0 < β ∧ β ∈ integrableExpSet id ν}

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
