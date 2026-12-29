-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import DirectedPolymer.CoarseGraining.Providers.C3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer
public section

theorem fractional_moment_bound_of_coarse_graining : (
∀ {d : ℕ+} {ι : Type u} [Countable ι]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n : ℕ+) (θ q : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
  (hq : 0 < q)
  (cell : LatticeSite d → ι)
  (g : ι → ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
  (hMeas : ∀ i, Measurable (g i))
  (hPos : ∀ i η, 0 < g i η)
  (C : ι → ℝ) (hC : ∀ i, 0 < C i)
  (a : ι → ι → ℝ≥0∞),
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  (∀ i, (∫⁻ η, (ENNReal.ofReal (g i η)) ^ (-θ / (1 - θ)) ∂P) ≤
    ENNReal.ofReal (C i)) →
  (∀ x : LatticeSite d, ∀ j : ι,
    (∫⁻ η, ENNReal.ofReal (g (cell x) η) *
      (∑' y : {y : LatticeSite d // cell y = j},
        normalizedPointToPointPartitionFunction p ν β hExp η
          0 n.val (Nat.zero_le _) x y.val) ∂P) ≤ a (cell x) j) →
  (∀ i, (ENNReal.ofReal (C i)) ^ (1 - θ) *
    (∑' j, (a i j) ^ θ) ≤ ENNReal.ofReal q) →
  ∀ (x : LatticeSite d) (k : ℕ+),
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp η
      0 (k.val * n.val) (Nat.zero_le _) x) ^ θ ∂P) ≤ (ENNReal.ofReal q) ^ k.val
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CoarseGraining.Providers.fractional_moment_bound_of_coarse_graining
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
