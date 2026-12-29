module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.KernelProfile
import Mathlib.Tactic
public import DirectedPolymer.StrongDisorderGap.TruncatedCollisionGreenFunction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
namespace Reveal
variable {d : ℕ+} (hd : FiniteWalk d)

/-- The two walks have the same increment law, which need not be symmetric. -/
@[expose] noncomputable def pairStep (j : ℕ) : FiniteKernel (LatticeSite d) :=
  (stepKernel hd ^ j) * kernelReflect (stepKernel hd ^ j)

@[expose] noncomputable def finiteWalkGreenKernel (n : ℕ) : FiniteKernel (LatticeSite d) :=
  ∑ j ∈ Finset.range n, pairStep hd (j+1)

@[expose] noncomputable def finiteCollisionGreen (n : ℕ+) : ℝ :=
  (finiteWalkGreenKernel hd n.val).coeff 0

theorem finiteWalkGreenKernel_diagonal (n : ℕ+) :
    (finiteWalkGreenKernel hd n.val).coeff 0 = finiteCollisionGreen hd n := rfl

theorem finiteWalkGreenKernel_nonneg (n : ℕ) : ∀ x, 0 ≤ (finiteWalkGreenKernel hd n).coeff x :=
  finiteKernel_sum_nonneg _ _ (fun j _ => by
    have h := finiteKernel_pow_nonneg _ (stepKernel_nonneg hd) (j+1)
    exact finiteKernel_mul_nonneg _ _ h (kernelReflect_nonneg _ h))

theorem kernelMass_finiteWalkGreenKernel (n : ℕ) :
    kernelMass (finiteWalkGreenKernel hd n) = (n : ℝ) := by
  simp [finiteWalkGreenKernel, pairStep, map_pow, map_sum, map_mul, stepKernel_mass,
    kernelMass_reflect]

theorem kernelReflect_finiteWalkGreenKernel (n : ℕ) :
    kernelReflect (finiteWalkGreenKernel hd n) = finiteWalkGreenKernel hd n := by
  unfold finiteWalkGreenKernel
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairStep, map_mul, kernelReflect_involutive, mul_comm]

theorem pairStep_zero (j : ℕ) :
    ENNReal.ofReal ((pairStep hd j).coeff 0) =
      referenceWalkCollisionProbabilityFromSites hd.val 0 0 j := by
  let f := stepKernel hd ^ j
  have hf : ∀ x, 0 ≤ f.coeff x := finiteKernel_pow_nonneg _ (stepKernel_nonneg hd) j
  change ENNReal.ofReal (kernelPairing f f) = _
  rw [kernelPairing_eq_sum, Finsupp.sum, ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_self_nonneg _)]
  unfold referenceWalkCollisionProbabilityFromSites
  simp_rw [transition_pow]
  change _ = ∑' x, ENNReal.ofReal (f.coeff x) * ENNReal.ofReal (f.coeff x)
  rw [tsum_eq_sum (s := f.coeff.support) (fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, ENNReal.ofReal_zero, zero_mul])]
  exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_mul (hf x)

theorem diagonal_eq (n : ℕ+) :
    ENNReal.ofReal (finiteCollisionGreen hd n) = truncatedCollisionGreenFunction hd.val n.val 0 0 := by
  unfold finiteCollisionGreen finiteWalkGreenKernel truncatedCollisionGreenFunction
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun j _ => pairStep_zero hd _
  · intro j _
    have h := finiteKernel_pow_nonneg _ (stepKernel_nonneg hd) (j+1)
    exact finiteKernel_mul_nonneg _ _ h (kernelReflect_nonneg _ h) 0

theorem potential_eq (n : ℕ) (f : FiniteKernel (LatticeSite d)) :
    kernelPotential (finiteWalkGreenKernel hd n) f =
      ∑ j ∈ Finset.range n, kernelEnergy (stepKernel hd ^ (j+1) * f) := by
  rw [finiteWalkGreenKernel, kernelPotential_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kernelPotential, pairStep, mul_comm (_ ^ _) (kernelReflect _), mul_assoc,
    kernelPairing_mul_left, kernelReflect_involutive, kernelEnergy]

theorem finiteWalkGreen_potential_nonneg (n : ℕ) (f : FiniteKernel (LatticeSite d)) :
    0 ≤ kernelPotential (finiteWalkGreenKernel hd n) f := by
  rw [potential_eq]
  exact Finset.sum_nonneg fun j _ => kernelEnergy_nonneg _

theorem finiteWalkGreen_potential_bound (n : ℕ)
    (f : FiniteKernel (LatticeSite d)) (M : ℝ) (hf : ∀ x, 0 ≤ f.coeff x)
    (hM : ∀ x, f.coeff x ≤ M) :
    kernelPotential (finiteWalkGreenKernel hd n) f ≤ (n : ℝ) * M * kernelMass f := by
  simpa only [kernelMass_finiteWalkGreenKernel] using
    kernelPotential_le_mass (finiteWalkGreenKernel hd n) f M (finiteWalkGreenKernel_nonneg hd n) hf hM

theorem finiteWalkGreen_potential_averaging_lower (n : ℕ) (f : FiniteKernel (LatticeSite d)) :
    -kernelEnergy (stepKernel hd * f) ≤
      kernelPotential (finiteWalkGreenKernel hd n) (stepKernel hd * f) -
        kernelPotential (finiteWalkGreenKernel hd n) f := by
  rw [potential_eq, potential_eq, ← Finset.sum_sub_distrib]
  let a := fun j : ℕ => kernelEnergy (stepKernel hd ^ (j+1) * f)
  simp_rw [← mul_assoc, ← pow_succ]
  change _ ≤ ∑ j ∈ Finset.range n, (a (j+1) - a j)
  rw [Finset.sum_range_sub]
  simpa only [a, zero_add, pow_one, zero_sub] using
    sub_le_sub (show 0 ≤ a n from kernelEnergy_nonneg _) (le_refl (a 0))

end Reveal

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
