module

public import DirectedPolymer.Foundations.LatticeSite

set_option autoImplicit false

namespace DirectedPolymer

@[expose] public section

/-- A finite sequence of ℓ increments; starting site and actual times are supplied separately. -/
abbrev PathIncrements (d : ℕ+) (ℓ : ℕ) := Fin ℓ → LatticeSite d

end
end DirectedPolymer
