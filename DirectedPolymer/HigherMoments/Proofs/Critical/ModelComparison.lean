module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.NormalizedLibraryComparison.PointToPlane
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.CollisionLibraryComparison.Comparison
public import DirectedPolymer.Frozen.DisorderPhases.NormalizedPartitionFunctionsEnvironmentShift

/-! Exact conversions from the library's countable path sums to the finite
signed-direction sums used by the already proved walk-pinning argument.
The internal finite formulas admit signed beta, and the environment shift covers
every starting time and site without assuming pointwise measurable coordinates. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical
public section

theorem simple_partition_eq_source {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (m N : ℕ) (hmN : m ≤ N)
    (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
      ν β hExp η m N hmN x =
      ENNReal.ofReal (Source.normalizedPartitionFunction d.property ν β hExp
        (environmentShift m x η) (N - m)) := by
  have hs := (normalizedPartitionFunctions_environmentShift
    (simpleSymmetricStepDistribution d) ν β hExp η m x
      0 (N - m) (Nat.zero_le _) 0 0).2
  have ht : m + (N - m) = N := Nat.add_sub_of_le hmN
  have hs' : normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
      ν β hExp (environmentShift m x η) 0 (N - m) (Nat.zero_le _) 0 =
      normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
        ν β hExp η m N hmN x := by
    simpa only [Nat.add_zero, ht, add_zero] using hs
  rw [← hs']
  exact Source.Auxiliary.library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction
    ν β hExp (environmentShift m x η) (N - m)

theorem source_normalized_partition_pos {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 < Source.normalizedPartitionFunction d.property ν β hExp η N := by
  unfold Source.normalizedPartitionFunction Source.partitionFunction
  apply mul_pos (Real.exp_pos _)
  apply div_pos
  · apply Finset.sum_pos
    · intro s _
      exact Real.exp_pos _
    · exact ⟨(fun _ => (⟨0, d.property⟩, false)), Finset.mem_univ _⟩
  · exact pow_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr d.property)) N

theorem simple_partition_finite {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (m N : ℕ) (hmN : m ≤ N)
    (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
      ν β hExp η m N hmN x ≠ ⊤ := by
  rw [simple_partition_eq_source ν β hExp η m N hmN x]
  exact ENNReal.ofReal_ne_top

theorem shift_index_injective {d : ℕ+} (m : ℕ) (x : LatticeSite d) :
    Function.Injective (fun j : ℕ+ × LatticeSite d =>
      ((⟨m + (j.1 : ℕ), lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩ : ℕ+),
        x + j.2)) := by
  intro i j hij
  have ht : (i.1 : ℕ) = (j.1 : ℕ) := by
    have hh := congrArg (fun k : ℕ+ × LatticeSite d => (k.1 : ℕ)) hij
    exact Nat.add_left_cancel hh
  have hx : i.2 = j.2 := add_left_cancel (congrArg Prod.snd hij)
  exact Prod.ext (Subtype.ext ht) hx

theorem shifted_iid {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hI : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m : ℕ) (x : LatticeSite d) :
    iIndepFun (fun j z => environmentShift m x (fun k => ω k z) j) P ∧
      (∀ j, IdentDistrib (fun z => environmentShift m x (fun k => ω k z) j) id P ν) := by
  exact ⟨hI.precomp (shift_index_injective m x), fun j => hLaw _⟩

end
end DirectedPolymer.Internal.HigherMoments.Critical
