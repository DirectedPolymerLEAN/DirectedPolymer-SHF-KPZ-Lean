module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators
namespace DirectedPolymer
public section

/-- Exponentially tilted probability kernel on strictly positive gap lengths.
The arguments require nonnegative original weights and a finite positive
normalizing sum. The original weights need not themselves sum to one. -/
@[expose] noncomputable def exponentiallyTiltedRenewalKernel
    (p : ℕ+ → ℝ) (b : ℝ)
    (_hp : ∀ r, 0 ≤ p r)
    (_hsum : Summable (fun r : ℕ+ => Real.exp (b * ((r : ℕ) : ℝ)) * p r))
    (_hpos : 0 < ∑' r : ℕ+, Real.exp (b * ((r : ℕ) : ℝ)) * p r)
    (r : ℕ+) : ℝ :=
  Real.exp (b * ((r : ℕ) : ℝ)) * p r /
    (∑' s : ℕ+, Real.exp (b * ((s : ℕ) : ℝ)) * p s)

end
end DirectedPolymer
