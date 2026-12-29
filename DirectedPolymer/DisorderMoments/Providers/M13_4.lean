module

public import DirectedPolymer.DisorderMoments.Providers.Support.ResultM13_4
public import DirectedPolymer.CollisionSecondMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι v
namespace DirectedPolymer.Internal.DisorderMoments.Providers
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
) := @DirectedPolymer.Internal.DisorderMoments.Proofs.M13_4

end
end DirectedPolymer.Internal.DisorderMoments.Providers
