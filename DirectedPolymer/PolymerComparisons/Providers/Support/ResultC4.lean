module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultC3
public import DirectedPolymer.PolymerComparisons.Providers.Support.MaximumConverse
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem C4 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, ⨆ n : ℕ, W n ζ ∂P) < ∞
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x W
  refine ⟨fun hw => ?_,weak_of_integrable_sup p ν β e P ω hi hl x⟩
  obtain ⟨hc,_,hu⟩ := C3 p ν β e P ω hi hl x hw
  exact hu.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.div_ne_top (by norm_num)
    (pow_ne_zero _ hc.ne')))

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
