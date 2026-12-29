module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSeries
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


/-- Divergence makes the centered error small relative to cumulative overlap.
The additive constant absorbs both the finite prefix and the initial log. -/
theorem log_comparison (I W b : ℕ → ℝ) (hn : ∀ n, 0 ≤ I n) (hp : ∀ n, 0 < W n)
    (hi : ¬ Summable I) {c C : ℝ} (hc : 0 < c)
    (hb : ∀ i, c * I i ≤ b i ∧ b i ≤ C * I i)
    (h : ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ Finset.range N,
      (1 + ∑ i ∈ Finset.range (n+1), I i)⁻¹ *
        (-Real.log (W (n+1) / W n) - b n)) atTop (𝓝 L)) :
    ∀ᶠ N in atTop,
      c/2 * (∑ n ∈ Finset.range N, I n) ≤ -Real.log (W N) ∧
      -Real.log (W N) ≤ (C+c/2) * (∑ n ∈ Finset.range N, I n) := by
  let X := fun n => -Real.log (W (n+1) / W n) - b n
  obtain ⟨L,hL⟩ := h
  obtain ⟨K,hK⟩ := normalized_sum_bound I X hn L hL (ε := c/8) (by positivity)
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp hi
  have he (N) : (∑ i ∈ Finset.range N, X i) = Real.log (W 0) - Real.log (W N) -
      ∑ i ∈ Finset.range N, b i := by
    have hx i : X i = (Real.log (W i) - Real.log (W (i+1))) - b i := by
      dsimp only [X]
      rw [Real.log_div (hp _).ne' (hp _).ne',neg_sub]
    simp_rw [hx]
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub']
  filter_upwards [hK,hdiv.eventually (eventually_ge_atTop
      ((K + |Real.log (W 0)| + c/4) / (c/4)))] with N hne hgt
  rw [he] at hne
  have hgt' := (div_le_iff₀ (show 0 < c/4 by positivity)).mp hgt
  have hlo : c * (∑ n ∈ Finset.range N, I n) ≤ ∑ n ∈ Finset.range N, b n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hb i).1
  have hhi : (∑ n ∈ Finset.range N, b n) ≤ C * ∑ n ∈ Finset.range N, I n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hb i).2
  exact ⟨by linarith only [(abs_le.mp hne).1,hgt',hlo,le_abs_self (Real.log (W 0))],
    by linarith only [(abs_le.mp hne).2,hgt',hhi,neg_le_abs (Real.log (W 0))]⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
