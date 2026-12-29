/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.WalkCollisionProbability.
Original source fingerprint: 4a27d83e3b37732227219b624312b75031698ea69a1f1935637e9da47259a649.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt
public import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkCollisionProbability {d : ℕ} (hd : 0 < d)
    (N : ℕ) : ℝ :=
  (∑ s : WalkSteps d N, ∑ t : WalkSteps d N,
    if walkPositionAt hd s N (le_refl N) = walkPositionAt hd t N (le_refl N)
      then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * N)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
