/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.ExpectedIntervalOverlap.
Original source fingerprint: db44ce64e159dc0fddf0c40afae4fb5658a9aa9764670b351708f9606cdd0b06.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.PolymerModel
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.PNat.Defs

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PolymerVisitProbability

open MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source

@[expose] public section

/-- Mean two-path overlap on the manuscript interval [a,b]. -/
noncomputable def expectedIntervalOverlap {d N : ℕ} (hd : 0 < d) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (a b : ℕ) (ha : 1 ≤ a)
    (_hab : a ≤ b) (hb : b ≤ N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    ∑ x ∈ Finset.univ.image (fun s : WalkSteps d N =>
        walkPositionAt hd s k.val ((Finset.mem_Icc.mp k.property).2.trans hb)),
      (polymerVisitProbability hd β ω k.val
        ⟨ha.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hb⟩ x) ^ 2) /
    ((Finset.Icc a b).card : ℝ)

end

end DirectedPolymer.Internal.HigherMoments.Critical.Source
