module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.Weighted
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem A1 : (
∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (hNonneg : ∀ᵐ y ∂μ, 0 ≤ y) (hMean : (∫ y, y ∂μ) = 1)
  (hTwo : MemLp (id : ℝ → ℝ) 2 μ)
  {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (Y : ι → Ω → ℝ)
  (hPair : Pairwise (fun i j => IndepFun (Y i) (Y j) P))
  (hLaw : ∀ i, IdentDistrib (Y i) id P μ)
  (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hSum : Summable a),
  let s := ∑' i, a i
  let S := fun ζ => ∑' i, a i * Y i ζ
  (∀ᵐ ζ ∂P, Summable (fun i => a i * Y i ζ)) ∧
  MemLp S 2 P ∧ (∫ ζ, S ζ ∂P) = s ∧
  (∫ ζ, (S ζ - s)^2 ∂P) = variance (id : ℝ → ℝ) μ * ∑' i, (a i)^2
) := by
  intro μ hμ hn hm h₂ ι hc Ω m P hP Y hp hl a ha hs
  simpa only [id_eq, hm, mul_one] using
    weighted_sum_variance (f := id) hn h₂ hp hl a ha hs

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
