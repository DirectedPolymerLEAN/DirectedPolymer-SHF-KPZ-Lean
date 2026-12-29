module

public import DirectedPolymer.RandomEnvironment.SpineBlock
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.SizeBiasedPathDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import DirectedPolymer.Spine.Proofs.Blocks
public import DirectedPolymer.Spine.Proofs.TrialsPartition
public import DirectedPolymer.Spine.Proofs.TrialsApplication
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
public section

theorem iIndepFun_and_identDistrib_partitionFunction_along_spine : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  {ι : Type v} (r s : ι → ℕ)
  (hmr : ∀ i, m ≤ r i) (hrs : ∀ i, r i + s i ≤ N)
  (hdisj : Pairwise fun i j =>
    Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : ι) (z : PathIncrements d (N - m) × Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (r i) (r i + s i) (Nat.le_add_right _ _)
      (pathPosition m N x z.1 ⟨r i, hmr i, by have := hrs i; omega⟩)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (s i) (Nat.zero_le _) 0)
      J (sizeBiasedDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
) := by
  exact iIndepFun_and_identDistrib_partitionFunction_along_spine_of_blocks.{u,v}
    (@iIndepFun_and_identDistrib_spineBlock.{u,v})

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
) := by
  exact probability_all_partitionFunctions_along_spine_le_of_blocks.{u,0}
    (@iIndepFun_and_identDistrib_partitionFunction_along_spine.{u,0})
end
end DirectedPolymer.Internal.Spine.Proofs
