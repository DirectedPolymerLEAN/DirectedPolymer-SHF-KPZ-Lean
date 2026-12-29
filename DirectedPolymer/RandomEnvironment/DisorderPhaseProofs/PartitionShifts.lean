module

public import DirectedPolymer.RandomEnvironment.EnvironmentShift
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.FiniteVolume.Identities.Concatenation

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem incrementPolymerWeight_environmentShift {d : ℕ+} {L : ℕ}
    (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (r m : ℕ) (z x : LatticeSite d) (a : PathIncrements d L) :
    incrementPolymerWeight p (gibbsFactor β (environmentShift r z ω)) m x a =
      incrementPolymerWeight p (gibbsFactor β ω) (r + m) (z + x) a := by
  unfold incrementPolymerWeight
  apply congrArg (fun t : ℝ => referencePathProbability p a * ENNReal.ofReal t)
  unfold incrementSiteWeight
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [gibbsFactor, environmentShift]
  apply congrArg Real.exp
  apply congrArg (fun t : ℝ => β * t)
  apply congrArg ω
  apply Prod.ext
  · apply Subtype.ext
    simp only [PNat.mk_coe, Nat.add_assoc]
  · exact (add_assoc z x (incrementPrefixSum a (j.val + 1))).symm

theorem partitionFunctions_environmentShift_proof : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ)
  (ω : ℕ+ × LatticeSite d → ℝ) (r : ℕ) (z : LatticeSite d)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (pointToPointPartitionFunction p (gibbsFactor β (environmentShift r z ω)) m n hmn x y =
    pointToPointPartitionFunction p (gibbsFactor β ω) (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x) (z + y)) ∧
  (pointToPlanePartitionFunction p (gibbsFactor β (environmentShift r z ω)) m n hmn x =
    pointToPlanePartitionFunction p (gibbsFactor β ω) (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x))
) := by
  intro d p β ω r z m n hmn x y
  constructor
  · rw [pointToPointPartitionFunction_eq_increment_sum,
      pointToPointPartitionFunction_eq_increment_sum]
    rw [show r + n - (r + m) = n - m by omega]
    apply tsum_congr
    intro a
    have heq : ((z + x) + ∑ i : Fin (n - m), a i = z + y) ↔
        (x + ∑ i : Fin (n - m), a i = y) := by
      rw [add_assoc, add_left_cancel_iff]
    simp only [heq]
    split_ifs
    · exact incrementPolymerWeight_environmentShift p β ω r m z x a
    · rfl
  · rw [pointToPlanePartitionFunction_eq_increment_sum,
      pointToPlanePartitionFunction_eq_increment_sum]
    rw [show r + n - (r + m) = n - m by omega]
    apply tsum_congr
    intro a
    exact incrementPolymerWeight_environmentShift p β ω r m z x a

theorem normalizedPointToPlane_eq_scalar {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunction p ν β hExp ω m n hmn x =
      ENNReal.ofReal (Real.exp (-((n - m : ℕ) : ℝ) * cgf id ν β)) *
        pointToPlanePartitionFunction p (gibbsFactor β ω) m n hmn x := by
  unfold normalizedPointToPlanePartitionFunction normalizedPointToPointPartitionFunction
    pointToPlanePartitionFunction
  exact ENNReal.tsum_mul_left

theorem normalizedPartitionFunctions_environmentShift_proof : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (r : ℕ) (z : LatticeSite d)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (normalizedPointToPointPartitionFunction p ν β hExp (environmentShift r z ω) m n hmn x y =
    normalizedPointToPointPartitionFunction p ν β hExp ω (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x) (z + y)) ∧
  (normalizedPointToPlanePartitionFunction p ν β hExp (environmentShift r z ω) m n hmn x =
    normalizedPointToPlanePartitionFunction p ν β hExp ω (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x))
) := by
  intro d p ν _ β hExp ω r z m n hmn x y
  have hraw := partitionFunctions_environmentShift_proof p β ω r z m n hmn x y
  constructor
  · unfold normalizedPointToPointPartitionFunction
    rw [hraw.1, Nat.add_sub_add_left]
  · rw [normalizedPointToPlane_eq_scalar, normalizedPointToPlane_eq_scalar,
      hraw.2, Nat.add_sub_add_left]

end
end DirectedPolymer.Internal.DisorderPhases
