/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.NormalizedDisorderWeightSpec.
Original source fingerprint: 05e61ebd4d20d2f5cef562371ebebc1b52d3a0eff42612db9964d99276c26ad7.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedDisorderWeight
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.NormalizedDisorderWeightSpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem normalizedDisorderWeight_spec : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν),
  (∀ y : ℝ, 0 < normalizedDisorderWeight ν β hExp y) ∧
    Integrable (normalizedDisorderWeight ν β hExp) ν ∧
    (∫ y, normalizedDisorderWeight ν β hExp y ∂ν) = 1
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.normalizedDisorderWeight_spec

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
