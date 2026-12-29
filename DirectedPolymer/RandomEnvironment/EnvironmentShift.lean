module

public import DirectedPolymer.Foundations.LatticeSite
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Group.Pi.Basic

set_option autoImplicit false
namespace DirectedPolymer
@[expose] public section

/-- Shift the origin of time by m and the origin of space by x. -/
def environmentShift {d : ℕ+} (m : ℕ) (x : LatticeSite d)
    (ω : ℕ+ × LatticeSite d → ℝ) : ℕ+ × LatticeSite d → ℝ :=
  fun j => ω (⟨m + (j.1 : ℕ), lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩, x + j.2)

end
end DirectedPolymer
