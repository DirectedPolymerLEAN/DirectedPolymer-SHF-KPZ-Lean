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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Cylinders
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open scoped ENNReal
open Set

/-- Count meetings at positive times by integrating over two independent paths. -/
lemma meetings {E : Type} [MeasurableSpace E] [Countable E] [DecidableEq E] [MeasurableSingletonClass E]
    (ρ : Measure (ℕ → E)) [IsProbabilityMeasure ρ] (S : (ℕ → E) → ℕ → E)
    (hm : ∀ j, Measurable (fun b => S b j)) :
    (∫⁻ b, ∑' j : ℕ+, (if S b.1 j.val = S b.2 j.val then (1 : ℝ≥0∞) else 0)
      ∂(ρ.prod ρ)) = ∑' j : ℕ+, ∑' z : E, ρ {b | S b j.val = z} ^ 2 := by
  let A (j : ℕ+) (z : E) := {b | S b j.val = z}
  have hA (j : ℕ+) (z : E) : MeasurableSet (A j z) := (hm _) (measurableSet_singleton z)
  let D (j : ℕ+) := {b : (ℕ → E) × (ℕ → E) | S b.1 j.val = S b.2 j.val}
  have hd (j : ℕ+) : D j = ⋃ z : E, (A j z ×ˢ A j z) := by
    ext b
    simp [D, A, eq_comm]
  have hs (j : ℕ+) : MeasurableSet (D j) := by
    rw [hd]
    exact MeasurableSet.iUnion (fun z => (hA j z).prod (hA j z))
  have hdis (j : ℕ+) : Pairwise (Function.onFun Disjoint (fun z => A j z ×ˢ A j z)) := by
    intro z z' h
    apply Set.disjoint_left.mpr
    intro b h1 h2
    exact h ((show S b.1 j.val = z from h1.1).symm.trans h2.1)
  have hf (b : (ℕ → E) × (ℕ → E)) (j : ℕ+) :
      (if S b.1 j.val = S b.2 j.val then (1 : ℝ≥0∞) else 0) =
        (D j).indicator 1 b := by
    by_cases he : S b.1 j.val = S b.2 j.val <;> simp [Set.indicator, D, he]
  simp_rw [hf]
  rw [lintegral_tsum (f := fun j => (D j).indicator 1) (fun j => (measurable_const.indicator (hs j)).aemeasurable)]
  refine tsum_congr fun j => ?_
  rw [lintegral_indicator_one (hs j), hd,
    measure_iUnion (hdis j) (fun z => (hA j z).prod (hA j z))]
  exact tsum_congr fun z => by rw [Measure.prod_prod, sq]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
