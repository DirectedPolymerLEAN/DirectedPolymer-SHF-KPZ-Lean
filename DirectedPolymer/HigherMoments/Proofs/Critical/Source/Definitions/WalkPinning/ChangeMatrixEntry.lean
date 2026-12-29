/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.ChangeMatrixEntry.
Original source fingerprint: 079ccd72f9fbfc0855d2fec6c887f251820d98f01f1cf09708bb863c54fa9ef7.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Interval

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningChangeMatrixEntry (L : ℕ+)
    (i j : ↥(Finset.Icc (1 : ℕ) (L : ℕ))) : ℝ :=
  if i = j then 0 else
    (Real.sqrt (((L : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ)))⁻¹ *
      (Real.sqrt (|((j.val : ℕ) : ℝ) - ((i.val : ℕ) : ℝ)|))⁻¹
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
