/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.LibraryComparison.
Original source fingerprint: 466bced624f66baa13b8ce4d72b5fbc609a89dc00f42ff0801b5b83ef8263ae9.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.FiniteVolume
public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.LibraryPointToPlanePartitionFunctionComparison
public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.LibraryPointToPointPartitionFunctionComparison
