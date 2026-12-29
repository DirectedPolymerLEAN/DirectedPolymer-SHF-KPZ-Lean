/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.PolymerPathWeight.
Original source fingerprint: 63cb85ab715d3f3c951077669ee228e55c8f9ba2fd6ad9eea9b0068ac771cfd1.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkPositionAt

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- The Gibbs weight, using disorder at manuscript times 1 through N. -/
noncomputable def polymerPathWeight {d N : ℕ} (hd : 0 < d) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) : ℝ :=
  Real.exp ((β : ℝ) * ∑ k : ↥(Finset.Icc (1 : ℕ) N),
    ω ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
      walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2))

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
