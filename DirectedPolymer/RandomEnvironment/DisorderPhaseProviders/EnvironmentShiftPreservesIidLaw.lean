module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.ShiftLaw

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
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
) := by
  exact environmentShift_preserves_iid_law_proof

end
end DirectedPolymer.Internal.DisorderPhases
