-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Almost sure invariance principles. Approved 22 December 2026, A2. -/
module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import DirectedPolymer.AlmostSureInvariance.Providers.A2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer
@[expose] public section


theorem polymerExpectation_sub_referenceWalk_tendsto_mean_sup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C)
    (hReplace : ∀ m : ℕ, Tendsto (fun n =>
      ∫ z, |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) atTop (𝓝 0)),
    let error := fun n η => ⨆ N : ℕ, ENNReal.ofReal
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)|
    (∀ n : ℕ, AEMeasurable (error n) P) ∧
    Tendsto (fun n => ∫⁻ η, error n η ∂P) atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.AlmostSureInvariance.Providers.A2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
