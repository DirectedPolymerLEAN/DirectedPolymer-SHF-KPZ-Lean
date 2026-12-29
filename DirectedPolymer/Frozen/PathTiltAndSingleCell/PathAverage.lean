-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.PathTiltedDisorderMeasure
public import DirectedPolymer.RandomEnvironment.FiniteEnvironmentTiltDensity
public import DirectedPolymer.RandomEnvironment.SpineSites
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.Pi

import DirectedPolymer.PathTiltAndSingleCell.Providers.A1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer
public section

theorem lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω)
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (hMeas : ∀ j, m < j.1.val → j.1.val ≤ n → AEMeasurable (ω j) P)
  (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P),
  (∫⁻ η, g η * normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) =
    ∑' a : PathIncrements d (n - m), referencePathProbability p a *
      (∫⁻ η, g η ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PathTiltAndSingleCell.Providers.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
