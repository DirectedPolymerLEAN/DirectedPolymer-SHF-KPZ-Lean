/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.TwoStepTilt.PairKernel.
Original source fingerprint: df360ef52aee8cd10279b626df5573bece2407f210ac1f7ea87ecfe09a359cb0.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.FiniteWalkKernels
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltPairFactor

open scoped BigOperators
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

/-- Endpoint weights of one actual modified pair, as a finite algebraic kernel. -/
@[expose] noncomputable def twoStepTiltPairKernel {d : ℕ} (_hd : 0 < d) (t : ℝ) :
    FiniteKernel (LatticeSite d) :=
  ∑ a : Fin d × Bool, ∑ b : Fin d × Bool,
    AddMonoidAlgebra.single (stepDisplacement a + stepDisplacement b)
      (((2 * (d : ℝ))⁻¹) ^ 2 * walkPinningTwoStepTiltPairFactor t a b)

/-- Difference-walk endpoint kernel over one pair of times. -/
@[expose] noncomputable def twoStepTiltBlockKernel {d : ℕ} (hd : 0 < d) (t : ℝ) :
    FiniteKernel (LatticeSite d) :=
  simpleWalkKernel hd ^ 2 * twoStepTiltPairKernel hd t

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
