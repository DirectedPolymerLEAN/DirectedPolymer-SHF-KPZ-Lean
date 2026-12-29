/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.WalkCollisionDefinitions.
Original source fingerprint: 94fe7e6815f525192c23349bfe44e39a050350b205226a657e9723f44e6d903e.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction

/-! Collision probabilities and their positive-time extended Green sum.
The joint return-series and finiteness theorem has its own frozen source file. -/
