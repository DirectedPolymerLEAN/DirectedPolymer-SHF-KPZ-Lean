module

public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultA1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Providers
@[expose] public section

theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1),
  let R := referenceWalkIncrementLaw p
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  ∀ u : ℝ, 0 < u →
    ENNReal.ofReal u *
      P {η | ∃ n : ℕ, n ≤ N ∧
        u ≤ |W η n F - (∫ b, F b ∂R) * W η n (fun _ => 1)|} ≤
    ENNReal.ofReal ((∫ η, |W η N (fun _ => 1) - W η m (fun _ => 1)| ∂P) +
      ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R))
) := @DirectedPolymer.Internal.AlmostSureInvariance.Proofs.A1

end
end DirectedPolymer.Internal.AlmostSureInvariance.Providers
