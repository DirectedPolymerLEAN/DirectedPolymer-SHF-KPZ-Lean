/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.EndpointPartitionMaxima.
Original source fingerprint: 9daab4ee26288451121bbb649469059acfb37c6d593a1ffc4be5798b0d394377.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPointToPointPartitionFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.FinitePartition
import Mathlib.Tactic.Positivity

/-! Point-to-point partition functions are nonnegative and vanish at every
endpoint which no finite walk can reach. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem pointToPointPartitionFunction_nonneg {d : ℕ} (hd : 0 < d) (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    0 ≤ pointToPointPartitionFunction hd β ω N x := by
  unfold pointToPointPartitionFunction
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact (polymerPathWeight_pos hd β ω s).le
    · exact le_rfl
  · positivity

theorem normalizedPointToPointPartitionFunction_nonneg {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d) :
    0 ≤ normalizedPointToPointPartitionFunction hd ν β hExp ω N x := by
  exact mul_nonneg (Real.exp_pos _).le
    (pointToPointPartitionFunction_nonneg hd β ω N x)

theorem pointToPointPartitionFunction_eq_zero_of_unreachable {d : ℕ} (hd : 0 < d)
    (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d)
    (hx : ∀ s : WalkSteps d N, walkPositionAt hd s N (le_refl N) ≠ x) :
    pointToPointPartitionFunction hd β ω N x = 0 := by
  unfold pointToPointPartitionFunction
  have hsum : (∑ s : WalkSteps d N,
      if walkPositionAt hd s N (le_refl N) = x then polymerPathWeight hd β ω s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right (hx s)
  rw [hsum, zero_div]

theorem normalizedPointToPointPartitionFunction_eq_zero_of_unreachable {d : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) (x : LatticeSite d)
    (hx : ∀ s : WalkSteps d N, walkPositionAt hd s N (le_refl N) ≠ x) :
    normalizedPointToPointPartitionFunction hd ν β hExp ω N x = 0 := by
  unfold normalizedPointToPointPartitionFunction
  rw [pointToPointPartitionFunction_eq_zero_of_unreachable hd β ω N x hx, mul_zero]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
