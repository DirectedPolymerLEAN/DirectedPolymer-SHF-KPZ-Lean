/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkCollisionGreenFunctionSpec.
Original source fingerprint: e5d2193b4c2fc9880c9d714515f122d5eb2ef11bd1496aaf5d81ab4b49b239cb.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkCollisionGreenFunctionSpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walkCollisionGreenFunction_spec : (
∀ (d : ℕ) (hd : 0 < d),
  (walkCollisionGreenFunction hd =
    ∑' j : ℕ+, ENNReal.ofReal
      ((∑ s : WalkSteps d (2 * (j : ℕ)),
        if walkPositionAt hd s (2 * (j : ℕ)) (le_refl (2 * (j : ℕ))) = 0
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * (j : ℕ)))) ∧
    (3 ≤ d → walkCollisionGreenFunction hd < ⊤)
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.walkCollisionGreenFunction_spec

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
