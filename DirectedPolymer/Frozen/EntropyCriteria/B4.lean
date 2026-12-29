-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Entropy and the critical inverse temperature. Approved 18 December 2026, B4. -/
module

public import DirectedPolymer.SizeBiasedDisorder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public import DirectedPolymer.EntropyCriteria.ReferenceWalkIncrementEntropy
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum

import DirectedPolymer.EntropyCriteria.Providers.B4
public import DirectedPolymer.Frozen.CriticalInverseTemperature.A2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem strongDisorder_of_incrementEntropy_lt_klDiv : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (_hEntropy : referenceWalkIncrementEntropy p <
    InformationTheory.klDiv (ν.tilted (fun r => β * r)) ν),
  StrongDisorder p ν β hExp P ω x
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EntropyCriteria.Providers.B4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
