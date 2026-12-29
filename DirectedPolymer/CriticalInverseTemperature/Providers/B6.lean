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


theorem strongDisorder_of_criticalInverseTemperature_lt : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hgt : criticalInverseTemperature p ν < ENNReal.ofReal β)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  StrongDisorder p ν β hExp P ω x
) := by
  intro d Ω _ p ν _ β e hgt P _ ω hi hl x
  by_contra hs
  have hw := (weak_iff_not_strong p ν β e P ω hi hl x).mpr hs
  have hc := (canonical_phases p ν β e P ω hi hl x).1.mp hw
  have hb : 0 < β := ENNReal.ofReal_pos.mp ((bot_le).trans_lt hgt)
  apply hgt.not_ge
  unfold criticalInverseTemperature
  exact le_sSup ⟨⟨β, hb.le⟩, e, ENNReal.ofReal_eq_coe_nnreal hb.le, hc⟩

end
end DirectedPolymer.Internal.CriticalInverseTemperature.Providers
