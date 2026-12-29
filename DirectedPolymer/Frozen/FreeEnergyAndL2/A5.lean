-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Free energy and the second-moment threshold. Approved 17 December 2026, A5. -/
module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

import DirectedPolymer.FreeEnergyAndL2.Providers.A5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem freeEnergy_continuous_and_tendstoUniformly : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d)
  (B : ℝ) (hB : 0 ≤ B)
  (hExpB : Integrable (fun r : ℝ => Real.exp (B * r)) ν),
  let I := Set.Icc 0 B
  let e := fun t : I =>
    integrable_exp_mul_of_nonneg_of_le (X := id) hExpB t.property.1 t.property.2
  let F := fun t : I => normalizedFreeEnergy p ν t (e t) hAbs
  let Fₙ := fun (N : ℕ+) (t : I) =>
    normalizedFiniteFreeEnergy p ν t (e t) hAbs P ω hLaw hIndep x N
  let Λ := fun t : I => cgf id ν t
  (∀ N, Continuous (Fₙ N) ∧ Continuous (fun t => Fₙ N t + Λ t)) ∧
  Continuous F ∧ Continuous (fun t => F t + Λ t) ∧
  TendstoUniformly Fₙ F atTop ∧
  TendstoUniformly (fun N t => Fₙ N t + Λ t) (fun t => F t + Λ t) atTop
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyAndL2.Providers.freeEnergy_continuous_and_tendstoUniformly
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
