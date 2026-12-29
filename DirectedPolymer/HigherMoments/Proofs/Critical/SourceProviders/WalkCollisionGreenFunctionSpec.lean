/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.WalkCollisionGreenFunctionSpec.
Original source fingerprint: 1f05351f35eafae6a02cf109b923b9609e18cccc67dfae3b8c462eb9b9acd17f.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.WalkGreenFiniteness

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem walkCollisionGreenFunction_spec : (
∀ (d : ℕ) (hd : 0 < d),
  (walkCollisionGreenFunction hd =
    ∑' j : ℕ+, ENNReal.ofReal
      ((∑ s : WalkSteps d (2 * (j : ℕ)),
        if walkPositionAt hd s (2 * (j : ℕ)) (le_refl (2 * (j : ℕ))) = 0
          then (1 : ℝ) else 0) / (2 * (d : ℝ)) ^ (2 * (j : ℕ)))) ∧
    (3 ≤ d → walkCollisionGreenFunction hd < ⊤)
) := by
  intro d hd
  exact ⟨walkCollisionGreenFunction_identity hd, fun hd3 => walkCollisionGreenFunction_lt_top hd hd3⟩

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
