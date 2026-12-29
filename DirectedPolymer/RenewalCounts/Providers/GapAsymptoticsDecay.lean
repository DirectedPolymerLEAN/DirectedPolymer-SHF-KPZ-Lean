module

public import DirectedPolymer.RenewalCounts.Proofs.Estimates.Decay

set_option autoImplicit false
open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer.Internal.RenewalCounts
public section

theorem tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics : (
∀ (K : PMF ℕ+) (p b : ℝ), 2 ≤ p → 0 < b →
  Tendsto (fun r : ℕ+ => (K r).toReal * Real.rpow (r : ℝ) p)
    atTop (nhds b) →
  ∀ (c δ₁ δ₂ : ℝ), 0 < c → 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 →
    Tendsto
      (fun n : ℕ+ => Real.rpow (n : ℝ) (1 - δ₂) *
        renewalCountLaplaceTransform K
          (c * Real.rpow (n : ℝ) (-δ₁)) (n : ℕ))
      atTop (nhds (0 : ℝ))
) :=
by
  intro K p b hp hb hK c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂
  obtain ⟨A, _hA, hmass⟩ := Estimates.gap_square_weight_bound K p b hp hb hK
  exact Estimates.count_laplace_transform_decay K A hmass c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂

end
end DirectedPolymer.Internal.RenewalCounts
