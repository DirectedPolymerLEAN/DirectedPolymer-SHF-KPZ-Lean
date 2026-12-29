/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TransitionProbability.
Original source fingerprint: 3bdeb5b2ed11953292ea3a23830f907259acd1332023445a5e19ea32b3d84c84.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def simpleWalkTransitionProbability {d : ℕ}
    (hd : 0 < d) (N : ℕ) (x : LatticeSite d) : ℝ :=
  (∑ s : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = x then (1 : ℝ) else 0) /
      (2 * (d : ℝ)) ^ N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
