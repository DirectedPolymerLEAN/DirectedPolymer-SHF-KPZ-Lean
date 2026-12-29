-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Infinite-volume polymers and full-path overlap. Approved 21 December 2026, A6. -/
module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability

import DirectedPolymer.InfiniteVolume.Providers.A6

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section



theorem exists_infiniteVolumePolymerMeasure : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ (m : ℕ) (y : LatticeSite d),
  ∃ κ : Kernel Ω (ℕ → LatticeSite d), IsMarkovKernel κ ∧
    ∀ᵐ η ∂P,
      let ξ := fun j => ω j η
      let μ := infiniteVolumePolymerPrefixProbability p ν β hExp ξ
      let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
      let S := fun (b : ℕ → LatticeSite d) (j : ℕ) => y + ∑ i ∈ Finset.range j, b i
      (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
        κ η {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) ∧
      (∀ ρ : Measure (ℕ → LatticeSite d), IsProbabilityMeasure ρ →
        (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
          ρ {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) → ρ = κ η) ∧
      (∀ (n : ℕ) (hmn : m ≤ n) (z : LatticeSite d),
        κ η {b | S b (n - m) = z} = transition m n hmn y z) ∧
      (∫⁻ b, ∑' j : ℕ+, (if S b.1 j.val = S b.2 j.val then (1 : ℝ≥0∞) else 0)
        ∂((κ η).prod (κ η))) =
        ∑' j : ℕ+, ∑' z, (transition m (m + j.val) (Nat.le_add_right m _) y z) ^ 2
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.InfiniteVolume.Providers.A6
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
