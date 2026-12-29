-- FROZEN_ANCHOR_PREFIX_BEGIN
/- First crossings, disorder phases and uniform moments. Approved 20 December 2026, A3. -/
module


import DirectedPolymer.FirstCrossings.Providers.A3
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem disorderPhases_iff_first_crossing_mean : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  (StrongDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) = 1) ∧
    (WeakDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) < 1)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FirstCrossings.Providers.A3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
