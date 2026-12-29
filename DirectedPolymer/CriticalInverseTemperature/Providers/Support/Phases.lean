module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitLaw
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature
@[expose] public section



/-- Equality on one event of probability one suffices for either phase. -/
lemma phases_congr {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω f : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (he : ∀ᵐ ζ ∂P, ∀ j, ω j ζ = f j ζ) (x : LatticeSite d) :
    (WeakDisorder p ν β e P ω x ↔ WeakDisorder p ν β e P f x) ∧
    (StrongDisorder p ν β e P ω x ↔ StrongDisorder p ν β e P f x) := by
  unfold WeakDisorder StrongDisorder
  constructor <;> constructor <;> intro h <;>
    filter_upwards [he, h] with ζ hζ hh <;> simpa only [hζ] using hh

/-- The measurable versions agree at every time-site simultaneously. -/
lemma weak_iff_not_strong {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) :
    WeakDisorder p ν β e P ω x ↔ ¬ StrongDisorder p ν β e P ω x := by
  obtain ⟨f, hm, hf, hν, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  obtain ⟨hw, hs⟩ := phases_congr p ν β e P ω f he x
  rw [hw, hs]
  obtain ⟨_, hor, hn⟩ := disorder_zero_one_law p ν β e P f hm hf hν x
  exact ⟨fun w s => hn ⟨w, s⟩, fun ns => hor.resolve_right ns⟩

end
end DirectedPolymer.Internal.CriticalInverseTemperature
