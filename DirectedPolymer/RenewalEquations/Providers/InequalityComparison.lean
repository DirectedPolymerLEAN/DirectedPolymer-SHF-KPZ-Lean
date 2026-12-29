module

public import DirectedPolymer.Renewal.RenewalMassFunction
import Mathlib.Tactic

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem le_of_renewal_convolution_inequalities : (
∀ (q : ℕ+ → ℝ), (∀ r, 0 ≤ q r) →
  ∀ (b a c : ℕ → ℝ),
    (∀ n, a n ≤ b n +
      ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
    (∀ n, b n +
      ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * c (n - (j.val + 1)) ≤ c n) →
    ∀ n, a n ≤ c n
) :=
by
  intro q hq b a c ha hc n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      calc
        a n ≤ b n + ∑ j : Fin n,
            q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1)) := ha n
        _ ≤ b n + ∑ j : Fin n,
            q ⟨j.val + 1, Nat.succ_pos j.val⟩ * c (n - (j.val + 1)) := by
          apply add_le_add le_rfl
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (hq _)
          exact ih (n - (j.val + 1)) (by have := j.isLt; omega)
        _ ≤ c n := hc n

end
end DirectedPolymer.Internal.RenewalEquations
