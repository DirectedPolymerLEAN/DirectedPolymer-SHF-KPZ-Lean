module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.EntropyCriteria.Providers.Support.ResultA3
public import DirectedPolymer.EntropyCriteria.Providers.Support.ResultB3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

theorem B4 : (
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
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl x h
  have hlim : Tendsto (fun c => referenceWalkIncrementEntropy p + ENNReal.ofReal c)
      (𝓝[>] (0 : ℝ)) (𝓝 (referenceWalkIncrementEntropy p)) := by
    simpa using (tendsto_const_nhds (x := referenceWalkIncrementEntropy p)).add
      (ENNReal.continuous_ofReal.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,hgap⟩ := (hp.and (hlim.eventually (gt_mem_nhds h))).exists
  apply (A3 p ν β e P ω hi hl x).2
  intro L hL
  have ht := B3 p ν β e P ω hi hl x c hc hgap
  have he : Tendsto (fun n : ℕ => Real.exp (c * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [he.eventually (eventually_ge_atTop L)] with n hn
    apply measure_mono
    exact fun η hη => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hn) hη
  · filter_upwards with n
    have := (sizeBiasedDisorderMeasure_spec p ν β e P ω hi hl 0 n (Nat.zero_le n) x).1
    exact prob_le_one

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
