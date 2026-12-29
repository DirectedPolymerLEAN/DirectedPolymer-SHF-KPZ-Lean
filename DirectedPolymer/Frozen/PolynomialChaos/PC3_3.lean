-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC3_3. -/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import DirectedPolymer.PolynomialChaos.ChaosMonomial
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos

import DirectedPolymer.PolynomialChaos.Providers.PC3_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem randomSet_partitionFunction_chaos : (
∀ {ι : Type uι} [DecidableEq ι] {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (σSq : ℝ)
  (hv : ∀ i, ∫ η, (ξ i η) ^ 2 ∂P = σSq)
  {α : Type uα} (p : PMF α) (S : α → Finset ι) (n : ℕ) (hS : ∀ a, p a ≠ 0 → (S a).card ≤ n),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then (p a).toReal else 0
  let W := fun a η => (p a).toReal * ∏ i ∈ S a, (1 + ξ i η)
  let Z := fun η => ∑' a, W a η
  let ψk := fun (k : ℕ) (A : Finset ι) => if A.card = k then ψ A else 0
  let M := fun z : α × α => (p z.1).toReal * (p z.2).toReal
  let L := fun z : α × α => (S z.1 ∩ S z.2).card
  (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
  HasPolynomialChaos P ξ ψ Z ∧ (∫ η, Z η ∂P) = 1 ∧
  HasSum (fun z => M z * (1 + σSq) ^ L z) (∫ η, (Z η) ^ 2 ∂P) ∧
  ∃ Y : ℕ → Ω → ℝ,
    (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    (Z =ᵐ[P] fun η => ∑ k ∈ Finset.range (n + 1), Y k η) ∧
    ∀ k : ℕ, Summable (fun A => (ψk k A) ^ 2) ∧
      Summable (fun z => M z * (Nat.choose (L z) k : ℝ)) ∧
      (∫ η, (Y k η) ^ 2 ∂P) = σSq ^ k * (∑' A, (ψk k A) ^ 2) ∧
      (∑' A, (ψk k A) ^ 2) = ∑' z, M z * (Nat.choose (L z) k : ℝ)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC3_3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
