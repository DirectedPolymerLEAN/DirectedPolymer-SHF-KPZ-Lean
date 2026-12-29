module

public import DirectedPolymer.Foundations.LatticeSite
public import Mathlib.Data.Set.Basic

set_option autoImplicit false
open scoped Classical
namespace DirectedPolymer
@[expose] public section

def coarseLatticeCell {d : ℕ+} (l : ℕ+) (y : LatticeSite d) :
    Set (LatticeSite d) :=
  {x | ∀ j : Fin d.val, (l.val : ℤ) * y j ≤ x j ∧
    x j < (l.val : ℤ) * (y j + 1)}

end
end DirectedPolymer
