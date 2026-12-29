/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.TimeWindow.Limit.
Original source fingerprint: 5ee5ffd78b8d181ed025897327314d0b00aef1b44972f575042939b4b5ed240d.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.TimeWindow.Scalars
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalCountLaplaceTransform
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.RenewalCountLaplaceTransformDecay

/-! Apply the proved renewal-count decay to the fixed law at the ceiling endpoint. -/

open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.TimeWindow
public section

theorem count_majorant_tendsto (K : PMF ℕ+) (p b C a γ r c : ℝ)
    (hp : 2 ≤ p) (hb : 0 < b)
    (hK : Tendsto (fun n : ℕ+ => (K n).toReal * (n : ℝ) ^ p) atTop (nhds b))
    (ha : 0 < a) (hγ : 0 < γ) (hc : 0 < c)
    (hδ1 : 0 < 1 / (2 * a)) (hδ12 : 1 / (2 * a) < 1 - r)
    (hδ2 : 1 - r < 1) :
    Tendsto
      (fun L : ℕ+ => Real.exp C *
        ((lowerEndpoint a L : ℝ) ^ r *
          renewalCountLaplaceTransform K
            (c * (lowerEndpoint a L : ℝ) ^ (-(1 / (2 * a))))
            (lowerEndpoint a L : ℕ)) ^ γ)
      atTop (nhds 0) := by
  have hdecay := renewal_count_laplace_transform_decay K p b hp hb hK
    c (1 / (2 * a)) (1 - r) hc hδ1 hδ12 hδ2
  have he : 1 - (1 - r) = r := by ring
  have hseq : Tendsto
      (fun M : ℕ+ => (M : ℝ) ^ r *
        renewalCountLaplaceTransform K (c * (M : ℝ) ^ (-(1 / (2 * a)))) (M : ℕ))
      atTop (nhds 0) := by
    simpa only [Real.rpow_eq_pow, he] using hdecay
  simpa only [Function.comp_def, mul_zero] using
    ((hseq.comp (lower_endpoint_tendsto a ha)).rpow_const_nhds_zero hγ).const_mul (Real.exp C)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.TimeWindow
