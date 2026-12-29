module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.ShiftBasics

set_option autoImplicit false
set_option linter.unusedVariables false
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem environmentShift_zero_and_comp : (
∀ {d : ℕ+} (ω : ℕ+ × LatticeSite d → ℝ),
  environmentShift 0 0 ω = ω ∧
  ∀ (m n : ℕ) (x y : LatticeSite d),
    environmentShift m x (environmentShift n y ω) = environmentShift (m + n) (x + y) ω
) := by
  exact environmentShift_zero_and_comp_proof

end
end DirectedPolymer.Internal.DisorderPhases
