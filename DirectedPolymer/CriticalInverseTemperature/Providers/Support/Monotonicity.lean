module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.BoundedLimit
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section



/-- Squeeze the truncated expectations between zero and the lower-parameter values. -/
lemma strong_up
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
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  StrongDisorder p ν β₁ hExp₁ P ω x → StrongDisorder p ν β₂ hExp₂ P ω x
) := by
  intro d Ω _ p ν _ β γ hb hle eγ P _ ω hi hl x eβ hs
  have ht := (bounded_test p ν β eβ P ω hi hl x).mp hs
  apply (bounded_test p ν γ eγ P ω hi hl x).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => comparison p ν β γ hb hle eγ P ω hi hl 0 n (Nat.zero_le n) x 1)

/-- Use the exclusive dichotomy at each of the two admissible parameters. -/
lemma weak_down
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
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  WeakDisorder p ν β₂ hExp₂ P ω x → WeakDisorder p ν β₁ hExp₁ P ω x
) := by
  intro d Ω _ p ν _ β γ hb hle eγ P _ ω hi hl x eβ hw
  apply (weak_iff_not_strong p ν β eβ P ω hi hl x).mpr
  intro hs
  exact (weak_iff_not_strong p ν γ eγ P ω hi hl x).mp hw
    (strong_up comparison p ν β γ hb hle eγ P ω hi hl x hs)

end
end DirectedPolymer.Internal.CriticalInverseTemperature
