module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelConvolution

/-! Identify endpoint probabilities with convolution powers and derive the
independent-difference and symmetric-return identities. -/

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
open DirectedPolymer.ReferenceWalkEstimates
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem endpointKernel_eq_pow {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ) :
    ConvolutionKernel.ofFunction (endpointProbability p n) =
      (ConvolutionKernel.ofFunction p)^n := by
  induction n with
  | zero =>
    ext z
    simp only [ConvolutionKernel.coeff_ofFunction, pow_zero,
      ConvolutionKernel.coeff_one, endpointProbability_zero]
    split_ifs <;> rfl
  | succ n ih =>
    ext z
    rw [ConvolutionKernel.coeff_ofFunction, pow_succ, ConvolutionKernel.coeff_mul,
      endpointProbability_add]
    apply tsum_congr
    intro x
    rw [← ih, ConvolutionKernel.coeff_ofFunction,
      ConvolutionKernel.coeff_ofFunction, endpointProbability_one]

theorem endpointProbability_eq_coeff_pow {d : ℕ+} (p : PMF (LatticeSite d))
    (n : ℕ) (z : LatticeSite d) :
    endpointProbability p n z = ((ConvolutionKernel.ofFunction p)^n).coeff z := by
  have h := congrArg (fun K : ConvolutionKernel (LatticeSite d) => K.coeff z)
    (endpointKernel_eq_pow p n)
  simpa only [ConvolutionKernel.coeff_ofFunction] using h

theorem differenceKernel_eq_mul_reflect {d : ℕ+} (p : PMF (LatticeSite d)) :
    ConvolutionKernel.ofFunction (differenceStepDistribution p) =
      (ConvolutionKernel.ofFunction p) *
        ConvolutionKernel.reflect (ConvolutionKernel.ofFunction p) := by
  ext z
  rw [ConvolutionKernel.coeff_ofFunction, differenceStepDistribution_apply,
    ConvolutionKernel.coeff_mul]
  apply tsum_congr
  intro x
  simp only [ConvolutionKernel.coeff_ofFunction, ConvolutionKernel.coeff_reflect, neg_sub]

theorem collision_eq_difference_return {d : ℕ+} (p : PMF (LatticeSite d))
    (n : ℕ) : referenceWalkCollisionProbability p n =
      referenceWalkTransitionProbability (differenceStepDistribution p)
        0 n (Nat.zero_le n) 0 0 := by
  let K := ConvolutionKernel.ofFunction p
  calc
    _ = ∑' z : LatticeSite d, (endpointProbability p n z)^2 :=
      collision_eq_endpointProbability_square_sum p n
    _ = ∑' z : LatticeSite d, (K^n).coeff z * (K^n).coeff z := by
      simp only [endpointProbability_eq_coeff_pow, pow_two, K]
    _ = ((K^n) * ConvolutionKernel.reflect (K^n)).coeff 0 := by
      rw [ConvolutionKernel.coeff_mul]
      simp only [ConvolutionKernel.coeff_reflect, zero_sub, neg_neg]
    _ = ((K * ConvolutionKernel.reflect K)^n).coeff 0 := by
      rw [mul_pow, ConvolutionKernel.reflect_pow]
    _ = endpointProbability (differenceStepDistribution p) n 0 := by
      rw [endpointProbability_eq_coeff_pow, differenceKernel_eq_mul_reflect]
    _ = _ := by
      rw [transition_eq_endpointProbability, Nat.sub_zero, sub_self]

theorem collision_eq_return_of_symmetric {d : ℕ+} (p : PMF (LatticeSite d))
    (h : ∀ z : LatticeSite d, p (-z) = p z) (n : ℕ) :
    referenceWalkCollisionProbability p n =
      referenceWalkTransitionProbability p 0 (2*n) (Nat.zero_le (2*n)) 0 0 := by
  rw [collision_eq_difference_return]
  simp only [transition_eq_endpointProbability, Nat.sub_zero, sub_self,
    endpointProbability_eq_coeff_pow]
  have hreflect : ConvolutionKernel.reflect (ConvolutionKernel.ofFunction p) =
      ConvolutionKernel.ofFunction p := by
    ext z
    simp only [ConvolutionKernel.coeff_reflect, ConvolutionKernel.coeff_ofFunction, h]
  rw [differenceKernel_eq_mul_reflect, hreflect, ← pow_two, ← pow_mul]

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
