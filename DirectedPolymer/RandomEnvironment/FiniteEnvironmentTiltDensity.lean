module

public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace DirectedPolymer
public section

/-- Product of normalized exponential factors on a finite selection of coordinates.
The selected exponential moments are finite; the laws and signed tilt parameters
may depend on the coordinate. -/
@[expose] noncomputable def finiteEnvironmentTiltDensity
    {ι : Type u} (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (A : Finset ι) (t : ι → ℝ)
    (_hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
    (η : ι → ℝ) : ℝ :=
  ∏ j ∈ A, Real.exp (t j * η j - cgf id (ν j) (t j))

end
end DirectedPolymer
