module

public import DirectedPolymer.FreeEnergy.Proofs.SpatialLaw
public import DirectedPolymer.FiniteVolume.Identities.Concatenation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- A partition function only uses the environment between its two terminal times. -/
theorem normalized_partitionFunctions_congr_on {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω ξ : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (h : ∀ j, m < j.1.val → j.1.val ≤ n → ω j = ξ j) (x : LatticeSite d) :
    (∀ y, normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y =
      normalizedPointToPointPartitionFunction p ν β hExp ξ m n hmn x y) ∧
    normalizedPointToPlanePartitionFunction p ν β hExp ω m n hmn x =
      normalizedPointToPlanePartitionFunction p ν β hExp ξ m n hmn x := by
  classical
  have hw (a : PathIncrements d (n - m)) :
      pathWeight (normalizedGibbsFactor ν β hExp ω) m n hmn x a =
      pathWeight (normalizedGibbsFactor ν β hExp ξ) m n hmn x a := by
    apply Subtype.ext
    change (∏ j : Fin (n - m), (normalizedDisorderWeight ν β hExp
      (ω (pathArrival m n hmn x a j))).val) =
      ∏ j : Fin (n - m), (normalizedDisorderWeight ν β hExp
      (ξ (pathArrival m n hmn x a j))).val
    apply Finset.prod_congr rfl
    intro j _
    rw [h (pathArrival m n hmn x a j) (by change m < m + j.val + 1; omega)
      (by change m + j.val + 1 ≤ n; omega)]
  have hpoint (y : LatticeSite d) :
      normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y =
      normalizedPointToPointPartitionFunction p ν β hExp ξ m n hmn x y := by
    simp_rw [normalized_pointToPoint_eq, pointToPointPartitionFunction,
      unnormalizedPolymerWeight, hw]
  refine ⟨hpoint, ?_⟩
  unfold normalizedPointToPlanePartitionFunction
  exact tsum_congr hpoint

/-- The countable endpoint concatenation identity for normalized partition functions. -/
theorem normalized_pointToPlane_concatenation {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunction p ν β hExp ω 0 (m + n) (Nat.zero_le _) x =
      ∑' y : LatticeSite d,
        normalizedPointToPointPartitionFunction p ν β hExp ω 0 m (Nat.zero_le _) x y *
          normalizedPointToPlanePartitionFunction p ν β hExp ω m (m + n)
            (Nat.le_add_right m n) y := by
  simp_rw [normalized_pointToPlane_eq, normalized_pointToPoint_eq]
  exact concatenate_pointToPlane p (normalizedGibbsFactor ν β hExp ω)
    0 m (m + n) (Nat.zero_le _) (Nat.le_add_right m n) x

/-- Resampling after m leaves the prefix in the first copy and the suffix in the second. -/
theorem normalized_resample_concatenation {d : ℕ+} {Ω : Type*}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m n : ℕ) (x : LatticeSite d) (w : Ω × Ω) :
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => resample {j : ℕ+ × LatticeSite d | m < j.1.val} ω j w)
      0 (m + n) (Nat.zero_le _) x =
      ∑' y : LatticeSite d,
        normalizedPointToPointPartitionFunction p ν β hExp
          (fun j => ω j w.1) 0 m (Nat.zero_le _) x y *
        normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j w.2) m (m + n) (Nat.le_add_right m n) y := by
  rw [normalized_pointToPlane_concatenation]
  apply tsum_congr
  intro y
  apply congrArg₂ (· * ·)
  · exact (normalized_partitionFunctions_congr_on p ν β hExp _ _ 0 m (Nat.zero_le _)
      (fun j _ hj => by simp only [resample, Set.mem_ofPred_eq,
        Nat.not_lt_of_ge hj, ite_false]) x).1 y
  · exact (normalized_partitionFunctions_congr_on p ν β hExp _ _ m (m + n)
      (Nat.le_add_right m n) (fun j hj _ => by
        simp only [resample, Set.mem_ofPred_eq, hj, ite_true]) y).2

end
end DirectedPolymer.Internal.FreeEnergy
