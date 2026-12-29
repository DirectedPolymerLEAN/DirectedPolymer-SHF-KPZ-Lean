module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem M13_2 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type uι} (s : Finset ι) (β : ι → ℝ)
  (hs : ∀ A ∈ s.powerset, Integrable (fun r : ℝ => Real.exp ((∑ i ∈ A, β i) * r)) ν),
  let X := fun r : ℝ => ∏ i ∈ s, (Real.exp (β i * r - cgf id ν (β i)) - 1)
  Integrable X ν ∧ (∫ r, X r ∂ν) =
    ∑ A ∈ s.powerset, (-1 : ℝ) ^ (s.card - A.card) *
      Real.exp (cgf id ν (∑ i ∈ A, β i) - ∑ i ∈ A, cgf id ν (β i))
) := by
  intro ν hν ι s β hs X
  let a := fun A : Finset ι => ∑ i ∈ A, β i
  let b := fun A : Finset ι => ∑ i ∈ A, cgf id ν (β i)
  let Y := fun (A : Finset ι) (r : ℝ) =>
    (-1 : ℝ) ^ (s.card - A.card) * (Real.exp (a A * r) * Real.exp (-(b A)))
  have he : X = fun r => ∑ A ∈ s.powerset, Y A r := by
    funext r
    dsimp only [X]
    simp only [sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA),
      ← Real.exp_sum, mul_comm]
    dsimp only [Y, a, b]
    rw [← Real.exp_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_neg_distrib]
  have hi : ∀ A ∈ s.powerset, Integrable (Y A) ν :=
    fun A hA => ((hs A hA).mul_const (Real.exp (-b A))).const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun A hA => ?_
  unfold Y
  rw [integral_const_mul, integral_mul_const]
  change _ * (mgf id ν (a A) * Real.exp (-b A)) = _
  rw [← exp_cgf (X := id) (t := a A) (hs A hA), ← Real.exp_add, ← sub_eq_add_neg]

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
