module

public import DirectedPolymer.Foundations.PathPosition
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open scoped Classical
namespace DirectedPolymer
@[expose] public section

noncomputable def spineSites {d : ℕ+} (m N : ℕ) (hmN : m ≤ N)
    (x : LatticeSite d) (a : PathIncrements d (N - m)) :
    Finset (ℕ+ × LatticeSite d) :=
  Finset.univ.image fun i : Fin (N - m) =>
    ((⟨m + i.val + 1, Nat.succ_pos _⟩ : ℕ+),
      pathPosition m N x a ⟨m + i.val + 1, by omega, by omega⟩)

end
end DirectedPolymer
