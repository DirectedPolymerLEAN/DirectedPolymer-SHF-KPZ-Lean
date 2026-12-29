module

public import DirectedPolymer.Foundations.PathPosition
public import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open scoped Classical
namespace DirectedPolymer
@[expose] public section

noncomputable def spineBlock {d : ℕ+} (m N : ℕ) (x : LatticeSite d)
    (a : PathIncrements d (N - m)) (ω : ℕ+ × LatticeSite d → ℝ)
    (r s : ℕ) (hmr : m ≤ r) (hrs : r + s ≤ N) :
    PathIncrements d s × (Fin s × LatticeSite d → ℝ) :=
  let y := pathPosition m N x a ⟨r, hmr, by omega⟩
  (fun i => a ⟨r - m + i.val, by omega⟩,
   fun j => ω (⟨r + j.1.val + 1, Nat.succ_pos _⟩, y + j.2))

end
end DirectedPolymer
