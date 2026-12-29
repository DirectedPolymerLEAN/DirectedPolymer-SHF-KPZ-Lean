module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Threshold
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.CapComparison
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Nonconstant
import Mathlib.Tactic
public import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature.Providers
@[expose] public section


theorem tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (β : ℝ) (hβ : 0 < β) (hlt : ENNReal.ofReal β < criticalInverseTemperature p ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let M : ℕ+ → Ω → ℝ := fun N ζ =>
    let w := gibbsFactor β (fun j => ω j ζ)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  (∀ᵐ ζ ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j ζ))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ ζ, M N ζ ∂P) atTop (𝓝 0)
) := by
  intro d Ω _ p ν _ hn β hb hlt P _ ω hi hl x
  obtain ⟨he, hw⟩ := subcritical capComparison p ν β hb.le hlt P ω hi hl x
  exact tendsto_expected_full_path_overlap_zero_of_weakDisorder ν β he
    (weight_nonconstant ν hn β hb he) p P ω hi hl x hw

end
end DirectedPolymer.Internal.CriticalInverseTemperature.Providers
