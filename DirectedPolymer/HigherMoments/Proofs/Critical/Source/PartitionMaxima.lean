/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.PartitionMaxima.
Original source fingerprint: 623f531e7a44a4b4af142cdf9d597fdfcb3c364ef0c12f54382d5af3d5fa90db.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.NormalizedPartitionFunctionMaximaSpec

/-! The two maximum values and their complete joint characterization.
Downstream proofs use `normalizedPartitionFunctionMaxima_spec`. -/
