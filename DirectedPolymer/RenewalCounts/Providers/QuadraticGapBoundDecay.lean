module

public import DirectedPolymer.RenewalCounts.Proofs.Estimates.Decay

set_option autoImplicit false
open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound : (
∀ (K : PMF ℕ+) (B : ℝ), 0 < B →
  (∀ r : ℕ+, (K r).toReal ≤ B / (r : ℝ) ^ 2) →
  ∀ (c δ₁ δ₂ : ℝ), 0 < c → 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
    Tendsto
      (fun n : ℕ+ => Real.rpow (n : ℝ) (1 - δ₂) *
        renewalCountLaplaceTransform K (c * Real.rpow (n : ℝ) (-δ₁)) (n : ℕ))
      atTop (nhds (0 : ℝ))
) :=
by
  intro K B _hB hK c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂
  have hmass (r : ℕ+) : (K r).toReal * (r : ℝ) ^ 2 ≤ B :=
    (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr r.pos))).mp (hK r)
  exact Estimates.count_laplace_transform_decay K B hmass c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂

end
end DirectedPolymer.Internal.RenewalCounts
