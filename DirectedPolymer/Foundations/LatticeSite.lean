module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.PNat.Defs

set_option autoImplicit false

namespace DirectedPolymer

@[expose] public section

/-- A site of the integer lattice in positive dimension d. -/
abbrev LatticeSite (d : ℕ+) := Fin (d : ℕ) → ℤ

end
end DirectedPolymer
