module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultB3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

lemma oscillation_bound {E : Type v} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : E →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (g : E →ᵇ ℝ) (k : ℕ), (∫ z, g z ∂μ) < ε ∧
      (∀ x, 0 ≤ g x) ∧ ∀ x y, |f x - f y| ≤ g x + k * dist x y := by
  let V := fun (k : ℕ) x y => dist (f x) (f y) - k * dist x y
  let G := fun k x => ⨆ y, V k x y
  have hb (k x y) : V k x y ≤ 2 * ‖f‖ :=
    (sub_le_self _ (by positivity)).trans (f.dist_le_two_norm x y)
  have hl (k x y) : V k x y ≤ G k x :=
    le_ciSup (f := V k x) ⟨_, by rintro _ ⟨z,rfl⟩; exact hb k x z⟩ y
  have hn (k x) : 0 ≤ G k x := by simpa [V] using hl k x x
  have hu (k x) : G k x ≤ 2 * ‖f‖ := by
    have : Nonempty E := ⟨x⟩
    exact ciSup_le (hb k x)
  have hc (k x z) : G k x - G k z ≤ dist (f x) (f z) + k * dist x z := by
    have : Nonempty E := ⟨x⟩
    apply sub_le_iff_le_add.mpr
    refine ciSup_le fun y => ?_
    have h := hl k z y
    unfold V at h ⊢
    linarith [dist_triangle (f x) (f z) (f y),
      mul_le_mul_of_nonneg_left (dist_triangle_left z y x) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have ct (k) : Continuous (G k) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    have he : Tendsto (fun z => dist (f z) (f x) + k * dist z x) (𝓝 x) (𝓝 0) := by
      simpa using ((f.continuous.continuousAt (x := x)).dist
        (tendsto_const_nhds (x := f x))).add
          ((tendsto_const_nhds (x := (k : ℝ))).mul
            ((tendsto_id : Tendsto (fun z => z) (𝓝 x) (𝓝 x)).dist (tendsto_const_nhds (x := x))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun z => dist_nonneg) ?_
    intro z
    dsimp only
    rw [Real.dist_eq,abs_le]
    exact ⟨by have h := hc k x z; rw [dist_comm (f x),dist_comm x] at h; linarith,hc k z x⟩
  have pt (x) : Tendsto (fun k => G k x) atTop (𝓝 0) := by
    have : Nonempty E := ⟨x⟩
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) (r/2) (half_pos hr)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*‖f‖ / δ))] with k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn _ _)]
    refine lt_of_le_of_lt (b := r/2) (ciSup_le fun y => ?_) (half_lt_self hr)
    unfold V
    by_cases hy : dist x y < δ
    · have h' := h (x := y) (by rwa [dist_comm])
      rw [dist_comm] at h'
      exact (sub_le_self _ (by positivity)).trans h'.le
    have h' := (div_le_iff₀ hδ).mp hk
    linarith [f.dist_le_two_norm x y,mul_le_mul_of_nonneg_left (le_of_not_gt hy) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hi : Tendsto (fun k => ∫ z, G k z ∂μ) atTop (𝓝 (∫ _ : E, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun k => (ct k).aestronglyMeasurable)
      (integrable_const (2*‖f‖)) (fun k => ae_of_all _ fun z =>
        (Real.norm_of_nonneg (hn k z)).le.trans (hu k z)) (ae_of_all _ pt)
  rw [integral_zero] at hi
  obtain ⟨k,hk⟩ := (hi.eventually (gt_mem_nhds hε)).exists
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨G k,ct k⟩ (2 * ‖f‖) ?_,k,hk, hn k,?_⟩
  · intro x y
    change dist (G k x) (G k y) ≤ _
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hn k x,hn k y,hu k x,hu k y]
  · intro x y
    rw [← Real.dist_eq]
    exact sub_le_iff_le_add.mp (hl k x y)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
