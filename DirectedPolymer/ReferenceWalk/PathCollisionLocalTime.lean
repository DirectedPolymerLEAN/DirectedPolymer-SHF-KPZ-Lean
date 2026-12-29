module

public import DirectedPolymer.Foundations.PathPosition

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical
namespace DirectedPolymer
@[expose] public section

/-- Number of collisions of two paths from the origin at times 1 through n. -/
noncomputable def pathCollisionLocalTime {d : ℕ+} (n : ℕ)
    (a b : PathIncrements d n) : ℕ :=
  ∑ j : Fin n,
    if pathPosition 0 n 0 a ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩ =
       pathPosition 0 n 0 b ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩
    then 1 else 0

end
end DirectedPolymer
