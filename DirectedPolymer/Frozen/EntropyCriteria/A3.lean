-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Entropy and the critical inverse temperature. Approved 18 December 2026, A3. -/
module

public import DirectedPolymer.SizeBiasedDisorder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public import DirectedPolymer.EntropyCriteria.ReferenceWalkIncrementEntropy
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum

import DirectedPolymer.EntropyCriteria.Providers.A3
public import DirectedPolymer.Frozen.CriticalInverseTemperature.A2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem strongDisorder_iff_sizeBiased_tail_tendsto_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (N : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) 0 N (Nat.zero_le N) x
  let Ptilde := fun N : ℕ => sizeBiasedDisorderMeasure
    p ν β hExp P ω 0 N (Nat.zero_le N) x
  StrongDisorder p ν β hExp P ω x ↔
  (∀ L : ℝ, 0 < L →
    Tendsto (fun N => Ptilde N {η | ENNReal.ofReal L < W N η}) atTop (𝓝 1))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.EntropyCriteria.Providers.A3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
