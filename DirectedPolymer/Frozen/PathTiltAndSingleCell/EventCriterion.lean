-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import DirectedPolymer.ReferenceWalk.CoarseLatticeCell
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import DirectedPolymer.PathTiltAndSingleCell.Providers.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1),
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (A : Set ((ℕ+ × LatticeSite d) → ℝ)) (hA : MeasurableSet A),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      P A ≤ ENNReal.ofReal ε →
      (∀ x ∈ coarseLatticeCell l 0,
        sizeBiasedDisorderMeasure p ν β hExp P (fun j η => η j)
          0 n.val (Nat.zero_le _) x Aᶜ ≤ ENNReal.ofReal ε) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PathTiltAndSingleCell.Providers.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
