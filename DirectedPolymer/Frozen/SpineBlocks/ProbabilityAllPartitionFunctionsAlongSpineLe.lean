-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
public import DirectedPolymer.RandomEnvironment.SpineBlock
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Lean.Elab.Tactic.Omega

import DirectedPolymer.Spine.Providers.B3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem probability_all_partitionFunctions_along_spine_le : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (s k : ℕ) (hfit : m + k * s ≤ N) (u : ℝ≥0∞),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : Fin k) (z : PathIncrements d (N - m) × Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (m + i.val * s) (m + i.val * s + s) (Nat.le_add_right _ _)
      (pathPosition m N x z.1 ⟨m + i.val * s, Nat.le_add_right _ _,
        by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩)
  let T := sizeBiasedDisorderMeasure p ν β hExp P ω 0 s (Nat.zero_le _) 0
  let q := T.real {η | u < normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 s (Nat.zero_le _) 0}
  J.real {z | ∀ i, Z i z ≤ u} = (1 - q) ^ k ∧
    (1 - q) ^ k ≤ Real.exp (-(k : ℝ) * q)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Spine.Providers.probability_all_partitionFunctions_along_spine_le
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
