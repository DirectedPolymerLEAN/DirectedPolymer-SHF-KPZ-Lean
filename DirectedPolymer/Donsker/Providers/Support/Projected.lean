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
public import DirectedPolymer.Donsker.Providers.Support.ResultA1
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
open DirectedPolymer.Internal.Donsker.Scalar
open scoped Matrix
noncomputable section
variable {d : ℕ+}
theorem projectVariance (p : PMF (LatticeSite d))
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (u : Direction d) :
    projectedVariance p u = u ⬝ᵥ referenceWalkCovariance p h *ᵥ u := by
  let Y (z : LatticeSite d) := ∑ i, u i * (z i : ℝ)
  have he : projectStep p u = fun z => Y z - ∑ i, u i * mean p i := by
    funext z
    simp [projectStep,proj,Y,mul_sub,Finset.sum_sub_distrib]
  unfold projectedVariance
  rw [he, variance_sub_const (measurable_of_countable Y).aestronglyMeasurable]
  simpa only [Y, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using (A1 p h).2 u

variable {p : PMF (LatticeSite d)} {m : ℕ → ℕ} {μ : ProbabilityMeasure (Paths d)}
theorem projectLaw
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (ht : TendstoInDistribution (fun n => path p (m n)) atTop id
      (fun _ => Walk p) (μ : Measure (Paths d))) (hm : Tendsto m atTop atTop)
    (s t : Time) (hst : s ≤ t) (u : Direction d) :
    (μ : Measure (Paths d)).map (fun y => proj u (y t - y s)) =
      normal ((t.val-s.val) * projectedVariance p u) := by
  rcases hst.eq_or_lt with hst|hst
  · subst t
    simp [proj,normal,Measure.map_const]
  have hl := mesh_eval ht hm (![s,t] : Fin 2 → Time)
  let g (z : Fin 2 → Direction d) := proj u (z 1 - z 0)
  have hg : Continuous g := by unfold g proj; fun_prop
  have hd := hl.continuous_comp hg
  have hw : TendstoInDistribution
      (fun n => bsum s.val t.val (m n) (X p u)) atTop
      (fun y : Paths d => proj u (y t - y s)) (fun _ => Walk p) (μ : Measure (Paths d)) := by
    refine hd.congr (fun n => .of_forall fun b => ?_) (.of_forall fun _ => rfl)
    exact mesh_proj_diff p u s t hst.le (m n) b
  obtain ⟨h2,h0⟩ := projMom p h u
  have hh := block_limit (X p u) ((increments p).comp (fun _ => projectStep p u)
    (fun _ => measurable_of_countable _)) (projIdent p u) h2 h0 s.val t.val s.property.1 hst
  rw [(projLaw p u 0).variance_eq] at hh
  have he := congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique hw.tendsto (tid_reindex hh m hm).tendsto)
  exact he.trans Measure.map_id

theorem incrementLaw
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (ht : TendstoInDistribution (fun n => path p (m n)) atTop id
      (fun _ => Walk p) (μ : Measure (Paths d))) (hm : Tendsto m atTop atTop)
    (s t : Time) (hst : s ≤ t) :
    HasLaw (fun y : Paths d => WithLp.toLp 2 (y t - y s))
      (multivariateGaussian 0 ((t.val - s.val) • referenceWalkCovariance p h)) (μ : Measure (Paths d)) := by
  have hc : Continuous (fun y : Paths d => WithLp.toLp 2 (y t - y s)) :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  refine ⟨hc.measurable.aemeasurable, Measure.ext_of_charFun ?_⟩
  funext u
  have hu : Continuous (fun y : Paths d => proj u.ofLp (y t - y s)) := by unfold proj; fun_prop
  have he : charFun ((μ : Measure (Paths d)).map (fun y => WithLp.toLp 2 (y t - y s))) u =
      charFun ((μ : Measure (Paths d)).map (fun y => proj u.ofLp (y t - y s))) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map hc.measurable.aemeasurable
      (by fun_prop), integral_map hu.measurable.aemeasurable (by fun_prop)]
    simp [PiLp.inner_apply, proj]
  have hs : 0 ≤ t.val - s.val := sub_nonneg.mpr hst
  rw [he, projectLaw h ht hm s t hst, charFun_multivariateGaussian ((A1 p h).1.smul hs)]
  have hv : 0 ≤ projectedVariance p u.ofLp := variance_nonneg _ _
  unfold normal
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (mul_nonneg hs hv), projectVariance p h,
    Matrix.smul_mulVec, dotProduct_smul]
  simp
end

end
end DirectedPolymer.Internal.Donsker.Proofs
