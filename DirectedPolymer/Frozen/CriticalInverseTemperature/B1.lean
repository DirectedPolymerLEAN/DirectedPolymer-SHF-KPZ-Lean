-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Critical inverse temperature. Approved 17 December 2026, B1. -/
module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.CriticalInverseTemperature.Definition

import DirectedPolymer.CriticalInverseTemperature.Providers.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CriticalInverseTemperature.Providers.disorderPhases_iff_canonical
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
