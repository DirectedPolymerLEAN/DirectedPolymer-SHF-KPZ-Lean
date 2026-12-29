module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer
@[expose] public section

def IsBrownianMotionLaw {d : ℕ} (covMatrix : Matrix (Fin d) (Fin d) ℝ)
    (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) : Prop :=
  covMatrix.PosSemidef ∧
  (∀ᵐ y ∂(μ : Measure C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)), y ⟨0, le_rfl, zero_le_one⟩ = 0) ∧
  HasIndepIncrements (fun t (y : C(Set.Icc (0 : ℝ) 1, Fin d → ℝ)) => y t) (μ : Measure _) ∧
  ∀ s t : Set.Icc (0 : ℝ) 1, s ≤ t →
    HasLaw (fun y : C(Set.Icc (0 : ℝ) 1, Fin d → ℝ) => WithLp.toLp 2 (y t - y s))
      (multivariateGaussian 0 ((t.val - s.val) • covMatrix)) (μ : Measure _)

end
end DirectedPolymer
