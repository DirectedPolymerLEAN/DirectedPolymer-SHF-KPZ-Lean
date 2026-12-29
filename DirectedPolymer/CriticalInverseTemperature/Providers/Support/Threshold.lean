module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Canonical
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Monotonicity
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section



/-- Strict inequality supplies a larger finite member even for an infinite supremum. -/
lemma subcritical
    (comparison : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (a : ℝ≥0∞),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  (∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β₂ hExp₂
    (fun j => ω j ζ) m n hmn x) a ∂P) ≤
    ∫⁻ ζ, min (normalizedPointToPlanePartitionFunction p ν β₁ hExp₁
      (fun j => ω j ζ) m n hmn x) a ∂P
)) : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 ≤ β) (hlt : ENNReal.ofReal β < criticalInverseTemperature p ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
    WeakDisorder p ν β hExp P ω x
) := by
  intro d Ω _ p ν _ β hβ hlt P _ ω hi hl x
  unfold criticalInverseTemperature at hlt
  obtain ⟨_, ⟨γ, eγ, rfl, hw⟩, h⟩ := lt_sSup_iff.mp hlt
  have hle : β ≤ (γ : ℝ) := le_of_not_gt fun hgt =>
    h.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hgt.le)
  have hreal := (canonical_phases p ν γ eγ P ω hi hl x).1.mpr hw
  exact ⟨integrable_exp_mul_of_nonneg_of_le (X := id) eγ hβ hle,
    weak_down comparison p ν β γ hβ hle eγ P ω hi hl x hreal⟩

end
end DirectedPolymer.Internal.CriticalInverseTemperature
