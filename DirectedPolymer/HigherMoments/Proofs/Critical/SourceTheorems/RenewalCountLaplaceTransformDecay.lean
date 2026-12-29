/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.RenewalCountLaplaceTransformDecay.
Original source fingerprint: b46a7ef09ad52f761ca8af4add92682cd13ae40ae411e43c83f37e29b8fd6222.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.RenewalCountLaplaceTransformDecay
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalCountLaplaceTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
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
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.renewal_count_laplace_transform_decay K p b hp hb hK c δ₁ δ₂ hc hδ₁ hδ₁₂ hδ₂

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
