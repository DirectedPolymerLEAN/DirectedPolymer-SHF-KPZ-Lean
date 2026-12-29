module

public import Mathlib.Probability.Distributions.Gaussian.Real
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Ehrhard.GaussianSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Compare two derivatives of a translated Gaussian average. The first
uses Scott Armstrong's Gaussian smoothing identity in our Critical2DKPZ
import. The other differentiates a bounded site response under the integral. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

private theorem site_standard (b : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ x, HasDerivAt f (b * (f x * (1 - f x))) x) :
    (∫ x, x * f x ∂gaussianReal 0 1) =
      b * (∫ x, f x * (1 - f x) ∂gaussianReal 0 1) := by
  let F : ℝ → ℝ → ℝ := fun t x => f (x + t)
  let D : ℝ → ℝ → ℝ := fun t x => b * (f (x+t) * (1 - f (x+t)))
  have hderiv (t x : ℝ) : HasDerivAt (fun s => F s x) (D t x) t := by
    simpa only [Function.comp_def, mul_one] using
      (hd (x+t)).comp t ((hasDerivAt_id' t).const_add x)
  have hbound (t x : ℝ) : ‖D t x‖ ≤ |b| := by
    obtain ⟨hp,hl⟩ := hb (x + t)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hl))]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right hp
      (sub_le_self 1 hp)).trans hl)
  have hfm (t : ℝ) : Measurable (F t) := hf.comp (measurable_id.add_const t)
  have hfi : Integrable (F 0) (gaussianReal 0 1) := by
    refine (integrable_const (1:ℝ)).mono' (hfm 0).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hb (x+0)).1]
    exact (hb _).2
  have hdm : Measurable (D 0) := measurable_const.mul ((hfm 0).mul (measurable_const.sub (hfm 0)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (μ := gaussianReal 0 1) (x₀ := (0:ℝ)) (s := Set.univ) (bound := fun _ => |b|)
    Filter.univ_mem (Eventually.of_forall fun x => (hfm x).aestronglyMeasurable) hfi
    hdm.aestronglyMeasurable (ae_of_all _ fun x t _ => hbound t x)
    (integrable_const _) (ae_of_all _ fun x t _ => hderiv t x)
  have he := (Critical2DKPZ.Ehrhard.hasDerivAt_integral_add_gaussianReal_zero hf hb).unique h.2
  simpa only [D, add_zero, integral_const_mul] using he

theorem site_scalar (μ : ℝ) (v : ℝ≥0) (β : ℝ) (q : ℝ → ℝ) (hq : Measurable q)
    (hb : ∀ x, q x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ x, HasDerivAt q (β * q x * (1 - q x)) x) :
    (∫ x, (x - μ) * q x ∂gaussianReal μ v) =
      (v:ℝ) * β * (∫ x, q x * (1 - q x) ∂gaussianReal μ v) := by
  let a : ℝ := Real.sqrt (v:ℝ)
  let u : ℝ → ℝ := fun x => a * x + μ
  have hu : Measurable u := (measurable_const.mul measurable_id).add_const μ
  have ha : a ^ 2 = (v:ℝ) := Real.sq_sqrt v.coe_nonneg
  have hlaw : (gaussianReal 0 1).map u = gaussianReal μ v := by
    change (gaussianReal 0 1).map ((· + μ) ∘ (a * ·)) = _
    rw [← Measure.map_map (show Measurable (fun x : ℝ => x + μ) by fun_prop) (show Measurable (fun x : ℝ => a * x) by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    exact congrArg (gaussianReal μ) (NNReal.eq ha)
  have he (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ x, g x ∂gaussianReal μ v) = ∫ z, g (u z) ∂gaussianReal 0 1 := by
    rw [← hlaw, integral_map hu.aemeasurable hg.aestronglyMeasurable]
  have hf (z : ℝ) :
      HasDerivAt (q ∘ u) ((a * β) * (q (u z) * (1 - q (u z)))) z := by
    have hz : HasDerivAt u a z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul a).add_const μ
    convert (hd (u z)).comp z hz using 1
    ring
  have hc := site_standard (a * β) (q ∘ u) (hq.comp hu) (fun z => hb (u z)) hf
  rw [he (fun x => (x - μ) * q x) ((measurable_id.sub_const μ).mul hq),
    he (fun x => q x * (1 - q x)) (hq.mul (measurable_const.sub hq))]
  calc
    _ = a * ∫ z, z * (q ∘ u) z ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by
        simp only [u, Function.comp_apply, add_sub_cancel_right, mul_assoc])
    _ = _ := by
      rw [hc, ← ha]
      simp only [Function.comp_apply]
      ring

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
