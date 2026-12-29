module

public import DirectedPolymer.Foundations.PathPosition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

open scoped BigOperators Classical

namespace DirectedPolymer

@[expose] public section

/-- Product of the strictly positive site weights at arrivals m+1 through n. -/
noncomputable def pathWeight {d : ℕ+}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) : {r : ℝ // 0 < r} :=
  let factor (j : Fin (n - m)) : {r : ℝ // 0 < r} :=
    w (⟨m + j.val + 1, Nat.succ_pos _⟩,
      pathPosition m n x a ⟨m + j.val + 1, by omega, by omega⟩)
  ⟨∏ j : Fin (n - m), (factor j).val,
    Finset.prod_pos (fun j _ => (factor j).property)⟩

end
end DirectedPolymer
