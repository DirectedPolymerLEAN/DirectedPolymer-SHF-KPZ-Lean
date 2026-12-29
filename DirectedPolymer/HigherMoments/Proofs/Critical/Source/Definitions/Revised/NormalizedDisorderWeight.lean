/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.NormalizedDisorderWeight.
Original source fingerprint: f5337968b22c868f386cafa7670906c129a83d614d9ba5561f6c591f62d52aa5.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def normalizedDisorderWeight
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (_hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) (y : ℝ) : ℝ :=
  Real.exp ((β : ℝ) * y - cgf id ν (β : ℝ))

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
