module

public import DirectedPolymer.Foundations.PathIncrements
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Order.Interval.Set.Defs

set_option autoImplicit false

open scoped BigOperators Classical

namespace DirectedPolymer

@[expose] public section

/-- Position at an actual time k in the closed interval from m to n. -/
def pathPosition {d : ℕ+} (m n : ℕ) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) (k : Set.Icc m n) : LatticeSite d :=
  x + ∑ j : Fin (n - m), if m + j.val + 1 ≤ k.val then a j else 0

end
end DirectedPolymer
