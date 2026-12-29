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
public import DirectedPolymer.Donsker.Providers.Support.ResultB1
public import DirectedPolymer.Donsker.Providers.Support.ResultB2
public import DirectedPolymer.Donsker.Providers.Support.ResultB3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

theorem B4 : (
∀ d : ℕ+,
  let p := simpleSymmetricStepDistribution d
  let covMatrix := ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  ∃ μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ),
    IsBrownianMotionLaw covMatrix μ ∧
    (∀ ρ, IsBrownianMotionLaw covMatrix ρ → ρ = μ) ∧
    TendstoInDistribution (rescaledWalkPath 0 (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _)
) := by
  intro d p covMatrix
  obtain ⟨hzero,h₂,_⟩ := simpleSymmetricStepDistribution_mean_and_second_moment d
  obtain ⟨μ,hm,hu⟩ := B1 p h₂
  have hlim := B2 p h₂ μ hm
  have he : referenceWalkCovariance p h₂ = covMatrix := B3 d
  rw [he] at hm hu
  refine ⟨μ,hm,hu,?_⟩
  have hc : (fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure) = 0 :=
    funext hzero
  dsimp only at hlim
  rw [hc] at hlim
  exact hlim

end
end DirectedPolymer.Internal.Donsker.Proofs
