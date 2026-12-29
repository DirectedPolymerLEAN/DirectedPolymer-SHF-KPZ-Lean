module

public import DirectedPolymer.Renewal.RenewalMassFunction
import DirectedPolymer.RenewalEquations.Summability

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem summable_and_tsum_le_of_renewal_convolution_inequality : (
∀ (a b : ℕ → ℝ) (q : ℕ+ → ℝ),
  (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → (∀ r, 0 ≤ q r) →
  Summable b → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ b n +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  Summable a ∧ (∑' n : ℕ, a n) ≤
    (∑' n : ℕ, b n) / (1 - ∑' r : ℕ+, q r)
) :=
by
  intro a b q ha hb hq hb_sum hq_sum hmass hrec
  have hz := DirectedPolymer.Internal.BasicRenewal.zeroExtendedGapWeight_summable_and_tsum q hq_sum
  have hr : ∀ n, a n ≤ b n + ∑ i ∈ Finset.range (n+1),
      DirectedPolymer.Internal.BasicRenewal.zeroExtendedGapWeight q i * a (n-i) := by
    intro n
    rw [sum_zeroExtendedGapWeight]
    exact hrec n
  have hmass0 : (∑' n : ℕ, DirectedPolymer.Internal.BasicRenewal.zeroExtendedGapWeight q n) < 1 := by
    rw [hz.2]
    exact hmass
  have result := NatConvolution.summable_of_defective_convolution a b
    (DirectedPolymer.Internal.BasicRenewal.zeroExtendedGapWeight q)
    ha hb (zeroExtendedGapWeight_nonneg q hq) hb_sum hz.1 hmass0 hr
  simpa only [hz.2] using result

end
end DirectedPolymer.Internal.RenewalEquations
