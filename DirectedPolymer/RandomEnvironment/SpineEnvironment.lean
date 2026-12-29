module

public import DirectedPolymer.RandomEnvironment.SpineSites
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false
open scoped Classical
namespace DirectedPolymer
@[expose] public section

noncomputable def spineEnvironment {d : ℕ+} (m N : ℕ) (hmN : m ≤ N)
    (x : LatticeSite d) (a : PathIncrements d (N - m))
    (ω : ℕ+ × LatticeSite d → ℝ) (ξ : ℕ+ → ℝ) :
    ℕ+ × LatticeSite d → ℝ :=
  fun j => if j ∈ spineSites m N hmN x a then ξ j.1 else ω j

end
end DirectedPolymer
