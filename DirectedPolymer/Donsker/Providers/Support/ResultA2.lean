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

open DirectedPolymer.Internal.Donsker.WalkLimits
theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) 1),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  let K : Matrix (Fin k × Fin d.val) (Fin k × Fin d.val) ℝ :=
    Matrix.of fun a b => min (t a.1).val (t b.1).val *
      referenceWalkCovariance p h₂ a.2 b.2
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  K.PosSemidef ∧
    TendstoInDistribution
      (fun n b => WithLp.toLp 2 (fun a : Fin k × Fin d.val =>
        rescaledWalkPath c (fun j => Real.sqrt j) n b (t a.1) a.2))
      atTop id (fun _ => referenceWalkIncrementLaw p) (multivariateGaussian 0 K)
) := by
  intro d p h k t c K
  let : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  obtain ⟨μ,hμ⟩ := brownianExists p h
  obtain ⟨hK,he⟩ := fdd hμ t
  have hl := (pathLimit p h μ hμ).continuous_comp (observe_cont t)
  refine ⟨hK, hl.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hm := hl.tendsto
  rw! [Measure.map_id]
  rw! [show (μ : Measure (Paths d)).map (observe t ∘ id) = multivariateGaussian 0 K from he] at hm
  exact hm

end
end DirectedPolymer.Internal.Donsker.Proofs
