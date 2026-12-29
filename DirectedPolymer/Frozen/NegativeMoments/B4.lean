-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Negative moments in weak disorder. Approved 20 December 2026, B4. -/
module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import DirectedPolymer.NegativeMoments.Providers.B4
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem normalizedPointToPlane_log_tendsto_Lp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (q : ℝ) (hq : 0 < q),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  let logW := fun n ζ => Real.log (W n ζ).toReal
  let logWlim := fun ζ => Real.log (Wlim ζ).toReal
  (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) < ∞ →
    (∀ n, MemLp (logW n) (ENNReal.ofReal q) P) ∧
    MemLp logWlim (ENNReal.ofReal q) P ∧
    (∀ᵐ ζ ∂P, Tendsto (fun n => logW n ζ) atTop (𝓝 (logWlim ζ))) ∧
    Tendsto (fun n => eLpNorm (logW n - logWlim) (ENNReal.ofReal q) P) atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.NegativeMoments.Providers.B4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
