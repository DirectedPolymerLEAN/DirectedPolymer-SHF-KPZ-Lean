module

public import DirectedPolymer.LogPartitionFunctionConcentration.Proofs.C1
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
public section

theorem log_pointToPlanePartitionFunction_centered_tail_le_explicit : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  let A : ℝ := ∫ r, (Y r) ^ (-ρ) ∂ν
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let F : Ω → ℝ := fun η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x).toReal
  let X : Ω → ℝ := fun η => F η - (∫ ξ, F ξ ∂P)
  Integrable F P ∧
  ∀ r u : ℝ, 0 ≤ r → 0 ≤ u → u ≤ ρ →
    let b : ℝ := Real.exp (-u * r + ((n - m : ℕ) : ℝ) * (A - 1) * (u / ρ) ^ 2)
    P.real {η | r ≤ X η} ≤ b ∧
    P.real {η | X η ≤ -r} ≤ b ∧
    P.real {η | r ≤ |X η|} ≤ 2 * b
) := by
  intro ν instν β ρ hρ hρ1 hExp hOpp Y A
  obtain ⟨_, hA, hm⟩ := log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.{u}
    ν β ρ hρ hρ1 hExp hOpp
  change 1 ≤ A at hA
  intro d Ω instΩ p P instP ω hIndep hLaw m n hmn x F X
  obtain ⟨hi, he⟩ := hm p P ω hIndep hLaw m n hmn x
  refine ⟨hi, ?_⟩
  intro r a hr ha haρ b
  obtain ⟨hp, hpu⟩ := he a ((abs_of_nonneg ha).trans_le haρ)
  obtain ⟨hn, hnu⟩ := he (-a) (by rwa [abs_neg, abs_of_nonneg ha])
  have upper : P.real {η | r ≤ X η} ≤ b := by
    refine (measure_ge_le_exp_mul_mgf (X := X) r ha hp).trans ?_
    dsimp only [b]
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left hpu (Real.exp_nonneg _)
  have lower : P.real {η | X η ≤ -r} ≤ b := by
    refine (measure_le_le_exp_mul_mgf (X := X) (-r) (neg_nonpos.mpr ha) hn).trans ?_
    dsimp only [b]
    rw [Real.exp_add, neg_neg, mul_neg, ← neg_mul]
    rw [neg_div, neg_sq] at hnu
    exact mul_le_mul_of_nonneg_left hnu (Real.exp_nonneg _)
  refine ⟨upper, lower, ?_⟩
  have incl : {η | r ≤ |X η|} ⊆ {η | r ≤ X η} ∪ {η | X η ≤ -r} := by
    intro η hη
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hη ⊢
    rcases le_abs.mp hη with h | h
    · exact Or.inl h
    · exact Or.inr (show X η ≤ -r by linarith)
  rw [two_mul]
  exact (measureReal_mono incl (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add upper lower))

end
end DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
