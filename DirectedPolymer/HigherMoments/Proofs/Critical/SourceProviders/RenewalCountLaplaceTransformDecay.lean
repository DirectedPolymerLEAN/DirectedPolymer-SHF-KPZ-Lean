/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.RenewalCountLaplaceTransformDecay.
Original source fingerprint: e415ab13766c484b0d0c77ce3aed8257766d88c06d454652449887e80a9adc39.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.RenewalDecay.Decay

open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
public section

theorem renewal_count_laplace_transform_decay
    (K : PMF ℕ+) (p b : ℝ) (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto
      (fun n : ℕ+ => (K n).toReal * Real.rpow (n : ℝ) p)
      atTop (nhds b))
    (c δ₁ δ₂ : ℝ) (hc : 0 < c)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < 1) :
    Tendsto
      (fun N : ℕ+ =>
        Real.rpow (N : ℝ) (1 - δ₂) *
          renewalCountLaplaceTransform K
            (c * Real.rpow (N : ℝ) (-δ₁)) (N : ℕ))
      atTop (nhds 0) :=
by
  exact Auxiliary.RenewalDecay.count_laplace_transform_decay
    K p b hp hb hK c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
