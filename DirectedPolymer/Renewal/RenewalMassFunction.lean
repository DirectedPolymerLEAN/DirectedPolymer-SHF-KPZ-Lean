module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators
namespace DirectedPolymer
public section

/-- Finite weighted sum over all positive-gap renewal chains from m to n.
This literal sum also permits signed real weights. For nonnegative probability gap
kernels it is the probability of renewing at n for the renewal process started at m.
The zero-gap chain is included when m = n. -/
@[expose] noncomputable def renewalMassFunction
    (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hmn : m ≤ n) : ℝ :=
  ∑ k ∈ Finset.range (n - m + 1), renewalKernelConvolution K k m n hmn

end
end DirectedPolymer
