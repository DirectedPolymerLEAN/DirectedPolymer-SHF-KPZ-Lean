module

public import DirectedPolymer.RandomEnvironment.EnvironmentShift
public import Mathlib.Probability.IdentDistribIndep

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem environmentShift_preserves_iid_law_proof : (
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
  intro d Ω _ ν _ P _ ω hMeas hIndep hLaw m x
  let g : (ℕ+ × LatticeSite d) → ℕ+ × LatticeSite d := fun j =>
    (⟨m + (j.1 : ℕ), lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩, x + j.2)
  have hg : Function.Injective g := by
    intro u v huv
    apply Prod.ext
    · apply Subtype.ext
      have h := congrArg (fun j : ℕ+ × LatticeSite d => (j.1 : ℕ)) huv
      exact Nat.add_left_cancel h
    · have h := congrArg (fun j : ℕ+ × LatticeSite d => j.2) huv
      exact add_left_cancel h
  have hI : iIndepFun (fun j => ω (g j)) P := iIndepFun.precomp hg hIndep
  refine ⟨(fun j => hMeas (g j)), hI, (fun j => hLaw (g j)), ?_⟩
  exact IdentDistrib.pi (fun j => (hLaw (g j)).trans (hLaw j).symm) hI hIndep

end
end DirectedPolymer.Internal.DisorderPhases
