/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeEpsilon.
Original source fingerprint: 7f70782b8d1990ba158a15c71e5d656a244029540c911c9a0a35879b5cf225f7.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.BlockQuadraticForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningChangeEpsilon {d : ℕ}
    (hd : 0 < d) (L : ℕ+) (K γ : ℝ) (_hγ : 0 < γ) (_hγ1 : γ < 1) : ℝ :=
  Real.rpow
    ((∑ s : WalkSteps d (L : ℕ),
      if K < walkPinningBlockQuadraticForm hd L s 1 (by simp) then (1 : ℝ) else 0) /
        (2 * (d : ℝ)) ^ (L : ℕ))
    ((1 - γ) / γ)
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
