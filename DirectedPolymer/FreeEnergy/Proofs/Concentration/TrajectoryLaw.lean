module

public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLogBounds
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
@[expose] public section

/-- The reference probability distribution on finite increment sequences. -/
noncomputable def referenceIncrementDistribution {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) : PMF (PathIncrements d (n - 0)) :=
  ⟨referencePathProbability p,
    ENNReal.summable.hasSum_iff.mpr (referencePathProbability_total p (n - 0))⟩

/-- Positions at the positive arrival times, as required by finite-path concentration. -/
noncomputable def pathTrajectory {d : ℕ+} {n : ℕ}
    (x : LatticeSite d) (a : PathIncrements d (n - 0)) : Fin (n - 0) → LatticeSite d :=
  fun i => (pathArrival 0 n (Nat.zero_le n) x a i).2

/-- The position-sequence law is the pushforward of the reference increment law. -/
noncomputable def referenceTrajectoryDistribution {d : ℕ+}
    (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ) :
    PMF (Fin (n - 0) → LatticeSite d) :=
  (referenceIncrementDistribution p n).map (pathTrajectory x)

/-- Group a nonnegative weighted sum according to the value of a map. -/
theorem pmf_map_weighted_tsum {α β : Type*} (q : PMF α) (f : α → β) (T : β → ℝ≥0∞) :
    (∑' b, q.map f b * T b) = ∑' a, q a * T (f a) := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  simp_rw [ite_mul, zero_mul]
  simp only [tsum_ite_eq]

/-- Rewrite a normalized path weight in terms of its position sequence. -/
theorem normalized_pathWeight_trajectory {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ) (x : LatticeSite d)
    (a : PathIncrements d (n - 0)) :
    (pathWeight (normalizedGibbsFactor ν β hExp ω) 0 n (Nat.zero_le n) x a).val =
      Real.exp (β * ∑ i : Fin (n - 0),
        ω (⟨i.val + 1, Nat.succ_pos i.val⟩, pathTrajectory x a i) -
          (n : ℝ) * cgf id ν β) := by
  have hj (i : Fin (n - 0)) : pathArrival 0 n (Nat.zero_le n) x a i =
      (⟨i.val + 1, Nat.succ_pos i.val⟩, pathTrajectory x a i) := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [pathArrival, Nat.zero_add]
    · rfl
  rw [← Real.exp_log (pathWeight (normalizedGibbsFactor ν β hExp ω)
    0 n (Nat.zero_le n) x a).property, log_normalized_pathWeight]
  congr 1
  simp_rw [hj]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show ((n - 0 : ℕ) : ℝ) = (n : ℝ) from
    congrArg (fun k : ℕ => (k : ℝ)) (Nat.sub_zero n)]

/-- The actual normalized point-to-plane function is a nonnegative mixture over trajectories.
This identity retains infinity and is pointwise, before any probabilistic finiteness argument. -/
theorem normalized_partition_trajectory_sum {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (n : ℕ) :
    normalizedPointToPlanePartitionFunction p ν β hExp ω 0 n (Nat.zero_le n) x =
      ∑' γ : Fin (n - 0) → LatticeSite d,
        referenceTrajectoryDistribution p x n γ * ENNReal.ofReal
          (Real.exp (β * ∑ i : Fin (n - 0), ω
            (⟨i.val + 1, Nat.succ_pos i.val⟩, γ i) - (n : ℝ) * cgf id ν β)) := by
  rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
  unfold referenceTrajectoryDistribution
  rw [pmf_map_weighted_tsum]
  apply tsum_congr
  intro a
  change referencePathProbability p a * ENNReal.ofReal
    (pathWeight (normalizedGibbsFactor ν β hExp ω) 0 n (Nat.zero_le n) x a).val = _
  rw [normalized_pathWeight_trajectory]
  rfl

/-- Logarithmic integrability holds for every finite prescribed position sequence. -/
theorem trajectory_log_integrable {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (n : ℕ) (γ : Fin (n - 0) → LatticeSite d) (c : ℝ) :
    Integrable (fun η => Real.log (Real.exp
      (β * ∑ i : Fin (n - 0), ω
        (⟨i.val + 1, Nat.succ_pos i.val⟩, γ i) η - c))) P := by
  simp_rw [Real.log_exp]
  have hcoord (j : ℕ+ × LatticeSite d) : Integrable (ω j) P :=
    (hLaw j).integrable_iff.mpr (hAbs.mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun r : ℝ => le_of_eq (Real.norm_eq_abs r)))
  exact ((integrable_finsetSum _ (fun i _ => hcoord _)).const_mul β).sub (integrable_const c)

end
end DirectedPolymer.Internal.FreeEnergy
