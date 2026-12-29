module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def referenceWalkCovariance {d : ℕ+} (p : PMF (LatticeSite d))
    (_h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure) :
    Matrix (Fin d.val) (Fin d.val) ℝ :=
  Matrix.of fun i j =>
    covariance (fun z : LatticeSite d => (z i : ℝ))
      (fun z : LatticeSite d => (z j : ℝ)) p.toMeasure

end
end DirectedPolymer
