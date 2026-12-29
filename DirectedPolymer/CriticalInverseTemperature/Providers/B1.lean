module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Canonical
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CriticalInverseTemperature.Providers
@[expose] public section


theorem disorderPhases_iff_canonical : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (ζ : ℕ+ × LatticeSite d → ℝ) => ζ j
  (WeakDisorder p ν β hExp P ω x ↔ WeakDisorder p ν β hExp Q X 0) ∧
  (StrongDisorder p ν β hExp P ω x ↔ StrongDisorder p ν β hExp Q X 0)
) := by
  exact canonical_phases

end
end DirectedPolymer.Internal.CriticalInverseTemperature.Providers
