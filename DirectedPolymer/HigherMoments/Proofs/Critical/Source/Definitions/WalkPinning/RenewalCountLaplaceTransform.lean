/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalCountLaplaceTransform.
Original source fingerprint: 163f484645be5d4d869d2aaac3eab5c9acb1d6bd75e6e198b7f48c0d125cbcb0.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic

open scoped BigOperators Classical ENNReal
open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def renewalCountLaplaceTransform
    (K : PMF ℕ+) (a : ℝ) (N : ℕ) : ℝ :=
  letI : MeasurableSpace ℕ+ := ⊤
  ∫ r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+,
    Real.exp (-a *
      ((Finset.univ.filter (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
        (∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
          j.val ≤ k.val), (r j : ℕ)) ≤ N)).card : ℝ))
    ∂MeasureTheory.Measure.pi (fun _ : ↥(Finset.Icc (1 : ℕ) N) => K.toMeasure)
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
