module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.Donsker.Providers.Support.Convergence
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
  (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  TendstoInDistribution (rescaledWalkPath c (fun j => Real.sqrt j))
    atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _)
) := by
  intro d p h μ hμ
  exact pathLimit p h μ hμ

end
end DirectedPolymer.Internal.Donsker.Proofs
