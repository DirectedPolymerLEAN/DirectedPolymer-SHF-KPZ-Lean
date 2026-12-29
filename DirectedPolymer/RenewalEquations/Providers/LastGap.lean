module

public import DirectedPolymer.Renewal.RenewalMassFunction
import DirectedPolymer.RenewalEquations.LastGap
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem renewalMassFunction_eq_sum_last_gap : (
∀ (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hmn : m ≤ n), m < n →
  renewalMassFunction K m n hmn =
    ∑ j : Fin (n - m),
      renewalMassFunction K m (m + j.val) (by omega) *
        K (m + j.val) ⟨n - (m + j.val), by have := j.isLt; omega⟩
) :=
by exact mass_last_gap

end
end DirectedPolymer.Internal.RenewalEquations
