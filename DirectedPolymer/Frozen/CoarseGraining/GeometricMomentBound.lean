-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import DirectedPolymer.CoarseGraining.Providers.C2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer
public section

theorem normalizedFreeEnergy_le_of_geometric_moment_bound : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (n : ℕ+) (θ C q : ℝ) (hθ : 0 < θ) (hC : 0 < C) (hq : 0 < q)
  (hMoment : ∀ k : ℕ+,
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 (k.val * n.val) (Nat.zero_le _) x) ^ θ ∂P) ≤ ENNReal.ofReal C * (ENNReal.ofReal q) ^ k.val),
  normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log q / (θ * (n.val : ℝ)) ∧
    (q < 1 → normalizedFreeEnergy p ν β hExp hAbs < 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.CoarseGraining.Providers.normalizedFreeEnergy_le_of_geometric_moment_bound
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
