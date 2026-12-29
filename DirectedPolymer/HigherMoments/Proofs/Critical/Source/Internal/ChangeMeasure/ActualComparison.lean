/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.ActualComparison.
Original source fingerprint: 11c3d8dc905294e6181fa0135fd2c1ec2e0bfba35d5a27da6a7be6e44ef9735f.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.ActualRenewalBounds
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ChangeMeasure.FiniteComparison.Uniform

/-! The generic short-span comparison applied to the actual proper renewal
kernel and its existing finite composition mass. Every premise is produced. -/
open scoped BigOperators
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
public section

theorem actual_uniform_short_span_comparison (ρ : ℝ) (hρ : 0 < ρ) :
    let K : ℕ → ℝ := threeDimensionalRenewalGap
    let u : ℕ → ℝ := fun n => DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _)
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∃ L0 : ℕ+, 4 ≤ L0.val ∧
      ∀ L : ℕ+, L0 ≤ L →
        (∀ s p q : ℕ, p ≤ s → s + L.val + 1 ≤ q →
          (∑ a ∈ Finset.Icc (s + 1) (s + L.val),
            ∑ b ∈ Finset.Icc a (s + L.val),
              if ((b - a : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then
                K (a - p) * u (b - a) * K (q - b) else 0) ≤
            ρ * (∑ a ∈ Finset.Icc (s + 1) (s + L.val),
              ∑ b ∈ Finset.Icc a (s + L.val), K (a - p) * u (b - a) * K (q - b))) ∧
        (∀ s p : ℕ, p ≤ s →
          (∑ a ∈ Finset.Icc (s + 1) (s + L.val),
            if ((s + L.val - a : ℕ) : ℝ) ≤ ε * (L.val : ℝ) then
              K (a - p) * u (s + L.val - a) else 0) ≤
            ρ * (∑ a ∈ Finset.Icc (s + 1) (s + L.val), K (a - p) * u (s + L.val - a))) := by
  obtain ⟨cK, CK, cU, CU, hcK, hCK, hcU, hCU, h⟩ := actual_renewal_gap_and_cumulative_bounds
  exact FiniteComparison.exists_uniform_short_span_comparison
    threeDimensionalRenewalGap
    (fun n => DirectedPolymer.renewalMassFunction
      (fun _ g => threeDimensionalRenewalGap g.val) 0 n (Nat.zero_le _))
    cK CK cU CU hcK hCK hcU hCU (fun n => (h n).2.1)
    (fun n hn => ((h n).1 hn).1) (fun n hn => ((h n).1 hn).2)
    (fun n => (h n).2.2.1) (fun n => (h n).2.2.2) ρ hρ

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure
