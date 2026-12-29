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
public import DirectedPolymer.Donsker.Providers.Support.Mesh
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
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
noncomputable section
variable {d : ℕ+} {M : Matrix (Coord d) (Coord d) ℝ} {μ : ProbabilityMeasure (Paths d)}
theorem pointLaw (hμ : IsBrownianMotionLaw M μ) (t : Time) :
    HasLaw (fun y : Paths d => WithLp.toLp 2 (y t))
      (multivariateGaussian 0 (t.val • M)) (μ : Measure _) := by
  have hl := hμ.2.2.2 ⟨0,le_rfl,zero_le_one⟩ t t.property.1
  simp only [sub_zero] at hl
  apply hl.congr
  filter_upwards [hμ.2.1] with y hy
  simp [hy]

theorem pointMoments (hμ : IsBrownianMotionLaw M μ) (t : Time) (i : Coord d) :
    MemLp (fun y : Paths d => y t i) 2 (μ : Measure (Paths d)) ∧
    (∫ y : Paths d, y t i ∂(μ : Measure (Paths d))) = 0 := by
  have hp := measurePreserving_eval_multivariateGaussian (μ := 0) (i := i)
    (hμ.1.smul t.property.1)
  have hl := hp.hasLaw.comp (pointLaw hμ t)
  refine ⟨hl.hasGaussianLaw.memLp_two, ?_⟩
  exact hl.integral_eq.trans integral_id_gaussianReal

theorem pathGaussian (hμ : IsBrownianMotionLaw M μ) :
    IsGaussianProcess (fun t (y : Paths d) => y t) (μ : Measure (Paths d)) := by
  refine hμ.2.2.1.isGaussianProcess (fun t => ?_) ?_
  · exact (pointLaw hμ t).hasGaussianLaw.map_equiv (PiLp.continuousLinearEquiv 2 ℝ _)
  · exact hμ.2.1

theorem pointCov (hμ : IsBrownianMotionLaw M μ) (s : Time) (i j : Coord d) :
    covariance (fun y : Paths d => y s i) (fun y : Paths d => y s j)
      (μ : Measure (Paths d)) = s.val * M i j := by
  have hl := pointLaw hμ s
  have he := covariance_eval_multivariateGaussian (μ := 0) (hμ.1.smul s.property.1) i j
  rw [← hl.map_eq, covariance_map (by fun_prop) (by fun_prop) hl.aemeasurable] at he
  exact he

theorem orderedCov (hμ : IsBrownianMotionLaw M μ) (s t : Time) (hst : s ≤ t) (i j : Coord d) :
    covariance (fun y : Paths d => y s i) (fun y : Paths d => y t j)
      (μ : Measure (Paths d)) = s.val * M i j := by
  let X (t : Time) (i : Coord d) (y : Paths d) := y t i
  have hX (t : Time) (i : Coord d) := (pointMoments hμ t i).1
  have hi : IndepFun (X s i) (X t j - X s j) (μ : Measure (Paths d)) :=
    (hμ.2.2.1.indepFun_eval_sub (r := ⟨0,le_rfl,zero_le_one⟩)
      s.property.1 hst hμ.2.1).comp (measurable_pi_apply i) (measurable_pi_apply j)
  have hh := covariance_add_right (hX s i) ((hX t j).sub (hX s j)) (hX s j)
  change covariance (X s i) (X t j - X s j + X s j) _ = _ at hh
  rw [sub_add_cancel, hi.covariance_eq_zero (hX s i) ((hX t j).sub (hX s j)), zero_add] at hh
  exact hh.trans (pointCov hμ s i j)

theorem pathCov (hμ : IsBrownianMotionLaw M μ) (s t : Time) (i j : Coord d) :
    covariance (fun y : Paths d => y s i) (fun y : Paths d => y t j)
      (μ : Measure (Paths d)) = min s.val t.val * M i j := by
  rcases le_total s t with h|h
  · rw [min_eq_left (show s.val ≤ t.val from h)]
    exact orderedCov hμ s t h i j
  rw [min_eq_right (show t.val ≤ s.val from h), covariance_comm, orderedCov hμ t s h]
  have hc : M j i = M i j := by simpa using congrFun (congrFun hμ.1.isHermitian.eq i) j
  rw [hc]
end

end
end DirectedPolymer.Internal.Donsker.Proofs
