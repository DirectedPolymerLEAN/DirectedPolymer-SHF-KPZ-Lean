module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitLaw

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem disorderPhases_environmentShift : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (m : ℕ) (z y : LatticeSite d),
  (WeakDisorder p ν β hExp P (fun j η => environmentShift m z (fun k => ω k η) j) x ↔
    WeakDisorder p ν β hExp P ω y) ∧
  (StrongDisorder p ν β hExp P (fun j η => environmentShift m z (fun k => ω k η) j) x ↔
    StrongDisorder p ν β hExp P ω y)
) := by
  exact disorderPhases_environmentShift_proof

end
end DirectedPolymer.Internal.DisorderPhases
