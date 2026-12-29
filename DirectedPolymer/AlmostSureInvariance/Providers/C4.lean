module

public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultC4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Providers
@[expose] public section

theorem C4 : (
∀ {d : ℕ+}
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let p := simpleSymmetricStepDistribution d
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1 →
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ)) μ),
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
        |polymerExpectation p (w η) x N
          (fun b => f (rescaledWalkPath 0 (fun j => Real.sqrt j) n b)) -
          (∫ y, f y ∂(μ : Measure _))| < ε
) := @DirectedPolymer.Internal.AlmostSureInvariance.Proofs.C4

end
end DirectedPolymer.Internal.AlmostSureInvariance.Providers
