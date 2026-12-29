module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

public import DirectedPolymer.DisorderMoments.Providers.Support.InfiniteSlope
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem M13_4 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let σSq := fun i => normalizedDisorderWeightVariance ν (β i) (hExp i)
  (∀ᶠ i in l, σSq i < ⊤) ∧
  Tendsto σSq l (𝓝 0) ∧
  (MemLp id 2 ν → Tendsto (fun i => (σSq i).toReal / β i ^ 2) l (𝓝 (Var[id; ν]))) ∧
  (¬ MemLp id 2 ν → Tendsto (fun i => (σSq i).toReal / β i ^ 2) l atTop)
) := by
  intro ν hν ι l β hβ hExp σSq
  rcases l.eq_or_neBot with hbot|hne
  · subst l
    simp [Tendsto]
  have hp : ∀ᶠ i in l, 0 < β i := hβ.eventually self_mem_nhdsWithin
  obtain ⟨j,hj⟩ := hp.exists
  have hlim : Tendsto σSq l (𝓝 0) := (second_moment_zero hj (hExp j)).comp hβ
  refine ⟨hlim.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞)<⊤)),hlim,?_⟩
  let U := fun t x : ℝ => (Real.exp (t*x)-1)/t
  have hh : (fun i => (σSq i).toReal / β i ^ 2) =ᶠ[l]
      fun i => Var[U (β i);ν] / (mgf id ν (β i)) ^ 2 := by
    filter_upwards [hp] with i hi
    exact (normalize_slope hi (hExp i) (U := U (β i)) (fun _ => rfl)).2.2.1
  have hm := (((right_raw hj (hExp j)).1.comp hβ).pow 2)
  rw [one_pow] at hm
  constructor
  · intro h2
    have hv := (finite_slope_variance hj (hExp j) h2).comp hβ
    have hs := hv.div hm one_ne_zero
    rw [div_one] at hs
    exact hs.congr' hh.symm
  · intro h2
    have hv := (infinite_slope_variance hj (hExp j) h2).1.comp hβ
    have hl := hv.atTop_mul_const (by norm_num : (0:ℝ)<1/2)
    apply tendsto_atTop_mono' _ _ hl
    filter_upwards [hh,hm.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i he hi
    rw [he,le_div_iff₀ (pow_pos (mgf_pos (X := id) (hExp i)) 2)]
    change Var[U (β i);ν] * (1 / 2) * mgf id ν (β i)^2 ≤ Var[U (β i);ν]
    have hi' : mgf id ν (β i)^2 < 2 := hi
    nlinarith [mul_nonneg (variance_nonneg (U (β i)) ν) (sub_nonneg.mpr hi'.le)]

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
