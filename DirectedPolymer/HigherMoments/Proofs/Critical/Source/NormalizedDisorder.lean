/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.NormalizedDisorder.
Original source fingerprint: 1e707706532211dca4ee258d1abd9b71d96f2a9b49a29fc5d0dd5ef95b731a8a.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedDisorderWeightVariance
public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.NormalizedDisorderWeightSpec

/-! The normalized disorder weight, its possibly infinite variance and its
positivity, integrability and mean-one property. -/
