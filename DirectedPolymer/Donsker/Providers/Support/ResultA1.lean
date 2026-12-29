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
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  (referenceWalkCovariance p h₂).PosSemidef ∧
  ∀ a : Fin d.val → ℝ,
    variance (fun z : LatticeSite d => ∑ i, a i * (z i : ℝ)) p.toMeasure =
      ∑ i, ∑ j, a i * referenceWalkCovariance p h₂ i j * a j
) := by
  intro d p h
  have hv (a : Fin d.val → ℝ) :
      variance (fun z : LatticeSite d => ∑ i, a i * (z i : ℝ)) p.toMeasure =
        ∑ i, ∑ j, a i * referenceWalkCovariance p h i j * a j := by
    let X (i : Fin d.val) (z : LatticeSite d) := a i * (z i : ℝ)
    have hX (i) : MemLp (X i) 2 p.toMeasure := (h i).const_mul (a i)
    rw [← covariance_self (by exact (measurable_of_countable _).aemeasurable),
      covariance_fun_sum_fun_sum hX hX]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [X, covariance_const_mul_left, covariance_const_mul_right,
      referenceWalkCovariance, Matrix.of_apply]
    ring
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, hv⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, referenceWalkCovariance, Matrix.of_apply]
    exact covariance_comm _ _
  · intro a
    have he := variance_nonneg (fun z : LatticeSite d => ∑ i, a i * (z i : ℝ)) p.toMeasure
    rw [hv] at he
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using he

end
end DirectedPolymer.Internal.Donsker.Proofs
