/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.NormalizedPartitionFunction.
Original source fingerprint: 459648f6b0598556f7ea81f41fc30fcef0da8d6ce417b4ff38e0365fae691e89.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.RevisedDefinitions
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Order.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def normalizedPartitionFunction {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (_hExp : Integrable (fun x : ℝ => Real.exp ((β : ℝ) * x)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * partitionFunction hd β ω N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
