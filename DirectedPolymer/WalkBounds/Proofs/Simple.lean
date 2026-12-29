module
public import DirectedPolymer.Spine.Proofs.BlockConditional
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.WalkBounds.Proofs
public section
open DirectedPolymer.Internal.Spine.Proofs

/-- Under the simple symmetric increment law, the integer ℓ¹ norm is one. -/
theorem step_unit (d : ℕ+) :
    ∀ᵐ z ∂(simpleSymmetricStepDistribution d).toMeasure,
      (∑ b : Fin d.val, (z b).natAbs) = 1 := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet]
  apply Set.disjoint_left.mpr
  intro z hz hn
  rw [PMF.mem_support_iff] at hz
  change (if (∑ i : Fin d.val, (z i).natAbs) = 1 then
    (((2 * d.val : ℕ) : ℝ≥0∞)⁻¹) else 0) ≠ 0 at hz
  exact hz (ite_eq_right hn)

theorem coord_bound (d : ℕ+) (b : Fin d.val) :
    ∀ᵐ z ∂(simpleSymmetricStepDistribution d).toMeasure,
      (z b : ℝ) ∈ Set.Icc (-1) 1 := by
  filter_upwards [step_unit d] with z hz
  have h := Finset.single_le_sum (f := fun j => (z j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [hz] at h
  constructor
  · exact_mod_cast (by omega : (-1 : ℤ) ≤ z b)
  · exact_mod_cast (by omega : z b ≤ (1 : ℤ))

theorem simpleSymmetricStepDistribution_mean_and_second_moment : (
∀ (d : ℕ+),
  let p := simpleSymmetricStepDistribution d
  (∀ b : Fin d.val, (∫ z, (z b : ℝ) ∂p.toMeasure) = 0) ∧
  (∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure) ∧
  (∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure) = 1
) := by
  intro d
  let p := simpleSymmetricStepDistribution d
  have hL (b : Fin d.val) : MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    filter_upwards [coord_bound d b] with z hz
    exact Real.norm_eq_abs _ ▸ abs_le.mpr hz
  refine ⟨?_, hL, ?_⟩
  · intro b
    rw [PMF.integral_eq_tsum p _ ((hL b).integrable (by norm_num))]
    let f := fun z : LatticeSite d => (p z).toReal • (z b : ℝ)
    have hneg (z : LatticeSite d) : f (-z) = -f z := by
      simp only [f, p, ReferenceWalkEstimates.simpleSymmetric_neg, Pi.neg_apply,
        Int.cast_neg, smul_neg]
    have he := (Equiv.neg (LatticeSite d)).tsum_eq f
    change (∑' z, f (-z)) = ∑' z, f z at he
    simp only [hneg, tsum_neg] at he
    change (∑' z, f z) = 0
    linarith
  · calc
      _ = ∫ _ : LatticeSite d, (1 : ℝ) ∂p.toMeasure := by
        apply integral_congr_ae
        filter_upwards [step_unit d] with z hz
        calc
          _ = ∑ b : Fin d.val, ((z b).natAbs : ℝ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have h := Finset.single_le_sum (f := fun j => (z j).natAbs)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ b)
            rw [hz] at h
            rcases (by omega : z b = -1 ∨ z b = 0 ∨ z b = 1) with h'|h'|h' <;>
              norm_num [h']
          _ = 1 := by exact_mod_cast hz
      _ = 1 := by simp

theorem simpleSymmetricStepDistribution_hasSubgaussianMGF : (
∀ (d : ℕ+) (b : Fin d.val),
  HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) 1
    (simpleSymmetricStepDistribution d).toMeasure
) := by
  intro d b
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable _).aemeasurable (coord_bound d b)
    ((simpleSymmetricStepDistribution_mean_and_second_moment d).1 b)
  convert h using 1
  norm_num [NNReal.eq_iff, Real.norm_eq_abs]

end
end DirectedPolymer.Internal.WalkBounds.Proofs
