module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.LapSum
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ) (b : ℝ),
  let H := referenceWalkCollisionLocalTimeLaplaceTransform p
  HasSum (fun z : PathIncrements d n × PathIncrements d n =>
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      Real.exp (-b * (pathCollisionLocalTime n z.1 z.2 : ℝ))) (H n b) ∧
  0 < H n b ∧ H 0 b = 1 ∧ H n 0 = 1 ∧
  1 - H n b = (1 - Real.exp (-b)) *
    ∑ j ∈ Finset.range n,
      (referenceWalkCollisionProbability p (j + 1)).toReal * H (n - (j + 1)) b
) := by
  intro d p n b H
  refine ⟨laplace_sum p n b, ?_, ?_, laplace_zero p n, laplace_eq p n b⟩
  · obtain ⟨hn,hp,he⟩ := expo_mean p n b
    exact lt_of_lt_of_eq (ENNReal.toReal_pos hp.ne' hn) he
  · have h := laplace_eq p 0 b
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero, sub_eq_zero] at h
    exact h.symm

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
