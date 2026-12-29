-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.EnvironmentShift
public import DirectedPolymer.RandomEnvironment.WeakDisorder
public import DirectedPolymer.RandomEnvironment.StrongDisorder
public import DirectedPolymer.MartingaleLimits
import DirectedPolymer.RandomEnvironment.DisorderPhaseProviders.EnvironmentShiftPreservesIidLaw

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem environmentShift_preserves_iid_law : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let shifted : (ℕ+ × LatticeSite d) → Ω → ℝ :=
    fun j η => environmentShift m x (fun k => ω k η) j
  (∀ j, Measurable (shifted j)) ∧
  iIndepFun shifted P ∧
  (∀ j, IdentDistrib (shifted j) id P ν) ∧
  IdentDistrib (fun η : Ω => environmentShift m x (fun j => ω j η))
    (fun η : Ω => fun j => ω j η) P P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.DisorderPhases.environmentShift_preserves_iid_law
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
