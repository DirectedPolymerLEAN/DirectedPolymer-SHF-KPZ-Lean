module

public import DirectedPolymer.Foundations.LatticeSite
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

namespace DirectedPolymer

@[expose] public section

/-- Single-site exponential Gibbs factor for finite real disorder and any real parameter β. -/
noncomputable def gibbsFactor {d : ℕ+} (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) : ℕ+ × LatticeSite d → {r : ℝ // 0 < r} :=
  fun j => ⟨Real.exp (β * ω j), Real.exp_pos _⟩

end
end DirectedPolymer
