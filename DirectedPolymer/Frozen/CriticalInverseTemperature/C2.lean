-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Critical inverse temperature. Approved 17 December 2026, C2. -/
module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

import DirectedPolymer.CriticalInverseTemperature.Providers.C2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (β : ℝ) (hβ : 0 < β) (hlt : ENNReal.ofReal β < criticalInverseTemperature p ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1),
  let M : ℕ+ → Ω → ℝ := fun N ζ =>
    let w := gibbsFactor β (fun j => ω j ζ)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ I : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
            η * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)},
        expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
          I.val.1 I.val.2 (Nat.zero_le _) I.property.2.1 I.property.2.2.1
    else 0
  (∀ᵐ ζ ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j ζ))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ ζ, M N ζ ∂P) atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CriticalInverseTemperature.Providers.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
