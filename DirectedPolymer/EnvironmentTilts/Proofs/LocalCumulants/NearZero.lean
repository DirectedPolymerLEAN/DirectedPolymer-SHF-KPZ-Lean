module

public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Adapted from the earlier full-path overlap proof
`Internal/LowTemperature/NearZeroCumulants.lean`. The selected absolute
exponential moment supplies a neighborhood of analyticity. No centering or
variance normalization is assumed: the local second derivative is bounded by
a positive constant chosen from the given law. This credit does not imply permission
to distribute the earlier source. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace DirectedPolymer.Internal.EnvironmentTilts.LocalCumulants
public section

theorem integrable_exp_mul_of_integrable_exp_abs (ν : Measure ℝ) {a t : ℝ}
    (ha : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) (ht : |t| ≤ a) :
    Integrable (fun x : ℝ => Real.exp (t * x)) ν := by
  refine ha.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t * x ≤ |t * x| := le_abs_self _
    _ = |t| * |x| := abs_mul _ _
    _ ≤ a * |x| := mul_le_mul_of_nonneg_right ht (abs_nonneg x)

theorem mem_interior_integrableExpSet_of_integrable_exp_abs (ν : Measure ℝ)
    {a t : ℝ} (ha : Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
    (ht : |t| < a) : t ∈ interior (integrableExpSet id ν) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds ht) ?_
  intro u hu
  exact integrable_exp_mul_of_integrable_exp_abs ν ha hu.le

theorem zero_mem_interior_integrableExpSet (ν : Measure ℝ)
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    0 ∈ interior (integrableExpSet id ν) := by
  obtain ⟨a, ha, hi⟩ := hexp
  exact mem_interior_integrableExpSet_of_integrable_exp_abs ν hi
    (by simpa only [abs_zero] using ha)

theorem exists_near_zero_second_derivative_upper_bound (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ t : ℝ, |t| < r →
      t ∈ interior (integrableExpSet id ν) ∧
        iteratedDeriv 2 (cgf id ν) t ≤ 2 * B := by
  let B : ℝ := |iteratedDeriv 2 (cgf id ν) 0| + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hz := zero_mem_interior_integrableExpSet ν hexp
  have hc : ContinuousAt (iteratedDeriv 2 (cgf id ν)) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticAt_cgf hz).iterated_deriv 2).continuousAt
  have hb0 : iteratedDeriv 2 (cgf id ν) 0 < 2 * B := by
    dsimp only [B]
    linarith only [le_abs_self (iteratedDeriv 2 (cgf id ν) 0),
      abs_nonneg (iteratedDeriv 2 (cgf id ν) 0)]
  have hbounds : ∀ᶠ t in 𝓝 (0 : ℝ),
      iteratedDeriv 2 (cgf id ν) t ∈ Iio (2 * B) := by
    apply hc
    exact Iio_mem_nhds hb0
  have hinterior : ∀ᶠ t in 𝓝 (0 : ℝ),
      t ∈ interior (integrableExpSet id ν) := isOpen_interior.mem_nhds hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hinterior.and hbounds)
  refine ⟨r, B, hr, hB, fun t ht => ?_⟩
  have h := hball (by simpa only [Real.dist_eq, sub_zero] using ht)
  exact ⟨h.1, h.2.le⟩

end
end DirectedPolymer.Internal.EnvironmentTilts.LocalCumulants
