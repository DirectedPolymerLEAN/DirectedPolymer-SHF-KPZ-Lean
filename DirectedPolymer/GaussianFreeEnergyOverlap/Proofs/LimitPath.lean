module

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.TrajectoryLaw
public import DirectedPolymer.Frozen.L2AndConcentration.CenteredLogarithms
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.CumulantConvexity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
open DirectedPolymer.Internal.FreeEnergy
@[expose] public section

/-- Sum the disorder over the arrival sites of a path starting at time zero. -/
noncomputable def pathEnergy {d : ℕ+} (ω : ℕ+ × LatticeSite d → ℝ)
    (x : LatticeSite d) (n : ℕ) (a : PathIncrements d (n - 0)) : ℝ :=
  ∑ i : Fin (n - 0), ω (pathArrival 0 n (Nat.zero_le n) x a i)

theorem pathWeight_eq_exp_pathEnergy {d : ℕ+} (ω : ℕ+ × LatticeSite d → ℝ)
    (x : LatticeSite d) (n : ℕ) (β : ℝ) (a : PathIncrements d (n - 0)) :
    (pathWeight (gibbsFactor β ω) 0 n (Nat.zero_le n) x a).val =
      Real.exp (β * pathEnergy ω x n a) := by
  rw [pathEnergy, Finset.mul_sum, Real.exp_sum]
  rfl

/-- Summing the path energies against the reference law first in extended reals
retains the possibility that the partition function is infinite. -/
theorem partition_lintegral {d : ℕ+} (p : PMF (LatticeSite d))
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (n : ℕ) (β : ℝ) :
    pointToPlanePartitionFunction p (gibbsFactor β ω) 0 n (Nat.zero_le n) x =
    ∫⁻ a, ENNReal.ofReal (Real.exp (β * pathEnergy ω x n a))
      ∂(referenceIncrementDistribution p n).toMeasure := by
  rw [pointToPlanePartitionFunction_eq_tsum, lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [unnormalizedPolymerWeight, pathWeight_eq_exp_pathEnergy,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  rfl

theorem partition_mgf {d : ℕ+} (p : PMF (LatticeSite d))
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (n : ℕ) (β : ℝ)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ω) 0 n (Nat.zero_le n) x ≠ ∞) :
    Integrable (fun a => Real.exp (β * pathEnergy ω x n a))
      (referenceIncrementDistribution p n).toMeasure ∧
    (pointToPlanePartitionFunction p (gibbsFactor β ω) 0 n (Nat.zero_le n) x).toReal =
      mgf (pathEnergy ω x n) (referenceIncrementDistribution p n).toMeasure β := by
  have hmeas := (measurable_of_countable
    (fun a => Real.exp (β * pathEnergy ω x n a))).aestronglyMeasurable
      (μ := (referenceIncrementDistribution p n).toMeasure)
  have hnonneg : 0 ≤ᵐ[(referenceIncrementDistribution p n).toMeasure]
      fun a => Real.exp (β * pathEnergy ω x n a) :=
    Eventually.of_forall fun _ => Real.exp_nonneg _
  rw [partition_lintegral] at hf ⊢
  exact ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).mpr (lt_top_iff_ne_top.mpr hf)⟩,
    (integral_eq_lintegral_of_nonneg_ae hnonneg hmeas).symm⟩

/-- At fixed disorder this is the cumulant generating function of the path energy.
Use Scott Armstrong's convexity theorem on its entire integrability domain. -/
theorem convexOn_log_partition {d : ℕ+} (p : PMF (LatticeSite d))
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (n : ℕ)
    (hf : ∀ β : ℝ, pointToPlanePartitionFunction p (gibbsFactor β ω)
      0 n (Nat.zero_le n) x ≠ ∞) :
    ConvexOn ℝ Set.univ (fun β : ℝ =>
      Real.log (pointToPlanePartitionFunction p (gibbsFactor β ω)
        0 n (Nat.zero_le n) x).toReal) := by
  let q := (referenceIncrementDistribution p n).toMeasure
  let H := pathEnergy ω x n
  have hset : integrableExpSet H q = Set.univ :=
    Set.eq_univ_of_forall fun β => (partition_mgf p ω x n β (hf β)).1
  have h := Critical2DKPZ.GaussianConvexity.convexOn_cgf_integrableExpSet q H
  rw [hset] at h
  refine h.congr fun β _ => ?_
  exact congrArg Real.log (partition_mgf p ω x n β (hf β)).2.symm

/-- Undo the deterministic normalization after averaging the integrable logarithm. -/
theorem normalizedFinite_plus_cgf {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (N : ℕ+) :
    normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N + cgf id ν β =
    (∫ η, Real.log (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 (N : ℕ) (Nat.zero_le _) x).toReal ∂P) / (N : ℝ) := by
  have hid : Integrable (fun r : ℝ => r) ν :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp
      (by simpa only [id_eq, Real.norm_eq_abs] using hAbs)
  have hi : Integrable (fun r : ℝ => β * r) ν := hid.const_mul β
  obtain ⟨_, _, hH, h, _⟩ := log_pointToPlanePartitionFunction_centered_eq_normalized
    p ν β hExp hi P ω hIndep hLaw 0 N (Nat.zero_le _) x
  rw [integral_congr_ae h, integral_add hH (integrable_const _),
    integral_const, probReal_univ, one_smul, Nat.sub_zero, add_div]
  unfold normalizedFiniteFreeEnergy
  congr 1
  have hN : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr N.pos)
  field_simp

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
