/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeWeight.
Original source fingerprint: 12f30ceb7612584da4687c2a81216881b2abaaf4e5747f993bef10047572b673.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ChangeEpsilon

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningChangeWeight {d N : ℕ}
    (hd : 0 < d) (L : ℕ+) (K γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (s : WalkSteps d N) (I : Finset ℕ+)
    (hI : ∀ k ∈ I, (k : ℕ) * (L : ℕ) ≤ N) : ℝ :=
  ∏ k : I,
    if K < walkPinningBlockQuadraticForm hd L s k.val (hI k.val k.property)
      then walkPinningChangeEpsilon hd L K γ hγ hγ1 else 1
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
