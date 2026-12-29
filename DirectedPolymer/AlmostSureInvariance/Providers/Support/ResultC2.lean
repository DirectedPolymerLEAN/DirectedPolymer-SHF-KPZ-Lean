module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultC1
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultB2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

theorem C2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1 →
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ),
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
        |polymerExpectation p (w η) x N
          (fun b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b)) -
          (∫ y, f y ∂(μ : Measure _))| < ε
) := by
  intro d p h₂ ν instν β hExp Ω ms P instP ω hIndep hLaw x hsmall
  obtain ⟨C, hC, h⟩ := C1.{u} p h₂ ν β hExp hsmall
  exact B2 p h₂ ν β hExp P ω hIndep hLaw x
    ⟨1/4, C, by norm_num, hC, h P ω hIndep hLaw x⟩

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
