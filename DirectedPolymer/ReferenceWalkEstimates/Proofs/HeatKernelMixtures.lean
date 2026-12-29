module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelConvolution
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelBinomialMoments
import Mathlib.Tactic

/-! Binomial mixtures of countably supported nonnegative kernels. This adapts
the argument in the companion’s `FiniteKernelMixtures.lean`
to extended nonnegative coefficients. -/

open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section
namespace ConvolutionKernel
variable {G : Type*} [AddCommGroup G]
noncomputable section

/-- A component bound propagates through a mixture by the binomial theorem. -/
theorem binomial_mixture_le (ν ρ : ConvolutionKernel G) (q : ℝ≥0∞)
    (B : ℕ → ℝ≥0∞) (hB : ∀ k z, (ν ^ k).coeff z ≤ B k) (m : ℕ) (z : G) :
    ((single 0 q * ν + ρ) ^ m).coeff z ≤
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ≥0∞) * q ^ k * B k * mass ρ ^ (m - k) := by
  rw [add_pow, coeff_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_pow, single_zero_pow]
  have h := mul_coeff_le_mass (ν ^ k) (ρ ^ (m - k)) (B k) (hB k) z
  rw [mass_pow] at h
  have hc : (((single 0 (q ^ k) * ν ^ k) * ρ ^ (m - k)) *
        (m.choose k : ConvolutionKernel G)).coeff z =
      (m.choose k : ℝ≥0∞) * q ^ k * ((ν ^ k) * ρ ^ (m - k)).coeff z := by
    rw [natCast_eq_single, mul_comm _ (single 0 _), single_mul_coeff, sub_zero]
    rw [mul_assoc, single_mul_coeff, sub_zero]
    exact (mul_assoc _ _ _).symm
  rw [hc]
  simpa only [mul_assoc] using mul_le_mul' (le_refl ((m.choose k : ℝ≥0∞) * q ^ k)) h

@[expose] def residual (f g : ConvolutionKernel G) : ConvolutionKernel G :=
  ofFunction (fun z => f.coeff z - g.coeff z)

omit [AddCommGroup G] in
@[simp] theorem coeff_residual (f g : ConvolutionKernel G) (z : G) :
    (residual f g).coeff z = f.coeff z - g.coeff z := rfl

omit [AddCommGroup G] in
theorem component_add_residual {f g : ConvolutionKernel G} (h : g ≤ f) :
    g + residual f g = f := by
  ext z
  exact add_tsub_cancel_of_le (h z)

omit [AddCommGroup G] in
theorem mass_residual {f g : ConvolutionKernel G} (h : g ≤ f)
    (hg : mass g ≠ ∞) : mass (residual f g) = mass f - mass g := by
  exact ENNReal.eq_sub_of_add_eq hg (by rw [add_comm, ← mass_add, component_add_residual h])

/-- A normalized countably supported kernel with a positive smoothing
component inherits the scalar binomial estimate. -/
theorem binomial_mixture_central_bound (ν ρ : ConvolutionKernel G) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hρ : mass ρ = ENNReal.ofReal (1 - q))
    (r : ℕ)
    (hν : ∀ k z, (ν ^ k).coeff z ≤ ENNReal.ofReal (normalizedCentralBinomial (k / 2) ^ r))
    (m : ℕ) (z : G) :
    ((single 0 (ENNReal.ofReal q) * ν + ρ) ^ m).coeff z ≤
      ENNReal.ofReal
        (((2 * ((r : ℝ) + 1)) ^ r / q ^ r) *
          Real.rpow ((m : ℝ) + 1) (-(r : ℝ) / 2)) := by
  have h := binomial_mixture_le ν ρ (ENNReal.ofReal q)
    (fun k => ENNReal.ofReal (normalizedCentralBinomial (k / 2) ^ r)) hν m z
  rw [hρ] at h
  have heq : (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ≥0∞) * ENNReal.ofReal q ^ k *
        ENNReal.ofReal (normalizedCentralBinomial (k / 2) ^ r) *
          ENNReal.ofReal (1 - q) ^ (m - k)) =
      ENNReal.ofReal (∑ k ∈ Finset.range (m + 1),
        binomialWeight q k m * normalizedCentralBinomial (k / 2) ^ r) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      mul_nonneg (binomialWeight_nonneg q hq0.le hq1 k m)
        (pow_nonneg (normalizedCentralBinomial_nonneg _) r))]
    apply Finset.sum_congr rfl
    intro k _
    rw [ENNReal.ofReal_mul (binomialWeight_nonneg q hq0.le hq1 k m)]
    unfold binomialWeight
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg (m.choose k)) (pow_nonneg hq0.le k)),
      ENNReal.ofReal_mul (Nat.cast_nonneg (m.choose k)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_pow (sub_nonneg.mpr hq1)]
    ring
  rw [heq] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (sum_binomialWeight_central_power_le q hq0 hq1 m r))

end
end ConvolutionKernel
end
end DirectedPolymer.ReferenceWalkEstimates
