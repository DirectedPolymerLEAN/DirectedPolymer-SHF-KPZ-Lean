module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdOrder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (m : ℕ),
  l2CriticalInverseTemperature p ν =
    sSup {b : ℝ≥0∞ | ∃ (β : ℝ≥0)
      (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
      b = (β : ℝ≥0∞) ∧
      (⨆ n : ℕ, ∫⁻ ζ, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j ζ) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P) < ∞}
) := by
  intro d Ω _ p ν _ P _ ω hl hi x m
  apply le_antisymm
  · by_contra! bad
    obtain ⟨b, hb, hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp bad
    obtain ⟨e,hprod⟩ := below_threshold p ν b b.property (by simpa using hb')
    have hs := (normalizedPointToPlane_second_moment_limit_and_criterion
      p ν b e P ω hi hl m x).2.2.2.mpr hprod
    exact hb.not_ge (le_sSup ⟨b,e,rfl,hs⟩)
  · apply sSup_le
    rintro _ ⟨b,e,rfl,hs⟩
    have hprod := (normalizedPointToPlane_second_moment_limit_and_criterion
      p ν b e P ω hi hl m x).2.2.2.mp hs
    exact le_sSup ⟨b,e,rfl,hprod.le⟩

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
