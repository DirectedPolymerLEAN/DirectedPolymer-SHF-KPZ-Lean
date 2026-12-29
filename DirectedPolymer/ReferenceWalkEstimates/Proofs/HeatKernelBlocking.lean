module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelMixtures
import Mathlib.Tactic

/-! A positive smoothing component in one fixed block gives a uniform
pointwise bound at every positive integer time. -/

open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section
namespace ConvolutionKernel
variable {G : Type*} [AddCommGroup G]
noncomputable section

/-- The block length and the component are fixed before the time and site.
This is an internal estimate; its component premises are constructed from the
increment law in `exists_smoothing_component`. -/
theorem upper_of_smoothing_component (f ν : ConvolutionKernel G)
    (hf : mass f = 1) (hν : mass ν = 1) (L : ℕ) (hL : 0 < L)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (r : ℕ)
    (hcomponent : single 0 (ENNReal.ofReal q) * ν ≤ f ^ L)
    (hbound : ∀ k z, (ν ^ k).coeff z ≤
      ENNReal.ofReal (normalizedCentralBinomial (k / 2) ^ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ z : G,
      (f ^ n).coeff z ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (-(r : ℝ) / 2)) := by
  let ρ := residual (f ^ L) (single 0 (ENNReal.ofReal q) * ν)
  have hblock : single 0 (ENNReal.ofReal q) * ν + ρ = f ^ L :=
    component_add_residual hcomponent
  have hρ : mass ρ = ENNReal.ofReal (1 - q) := by
    have hc : mass (single 0 (ENNReal.ofReal q) * ν) = ENNReal.ofReal q := by
      rw [mass_mul, mass_single, hν, mul_one]
    change mass (residual (f ^ L) (single 0 (ENNReal.ofReal q) * ν)) = _
    rw [mass_residual hcomponent (by rw [hc]; exact ENNReal.ofReal_ne_top)]
    rw [mass_pow, hf, one_pow, hc, ENNReal.ofReal_sub 1 hq0.le, ENNReal.ofReal_one]
  let A : ℝ := (2 * ((r : ℝ) + 1)) ^ r / q ^ r
  let e : ℝ := -(r : ℝ) / 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hLm (m : ℕ) (z : G) :
      (f ^ (L * m)).coeff z ≤ ENNReal.ofReal (A * Real.rpow ((m : ℝ) + 1) e) := by
    rw [pow_mul, ← hblock]
    exact binomial_mixture_central_bound ν ρ q hq0 hq1 hρ r hbound m z
  have hall (n : ℕ) (z : G) :
      (f ^ n).coeff z ≤ ENNReal.ofReal (A * Real.rpow (((n / L : ℕ) : ℝ) + 1) e) := by
    have hn : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
    conv_lhs => rw [hn, pow_add]
    have h := mul_coeff_le_mass (f ^ (L * (n / L))) (f ^ (n % L))
      (ENNReal.ofReal (A * Real.rpow (((n / L : ℕ) : ℝ) + 1) e)) (hLm (n / L)) z
    simpa only [mass_pow, hf, one_pow, mul_one] using h
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLe : 0 < Real.rpow (L : ℝ) e := Real.rpow_pos_of_pos hLR e
  refine ⟨A / Real.rpow (L : ℝ) e, div_pos hA hLe, ?_⟩
  intro n hn z
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (n : ℝ) / L ≤ ((n / L : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hLR).2
    have hNat : n ≤ L * (n / L + 1) := by
      have hmod := Nat.mod_lt n hL
      have heq := Nat.div_add_mod n L
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hR : (n : ℝ) ≤ (L : ℝ) * (((n / L : ℕ) : ℝ) + 1) := by
      exact_mod_cast hNat
    simpa only [mul_comm] using hR
  have he : e ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) (by norm_num)
  have hpow : Real.rpow (((n / L : ℕ) : ℝ) + 1) e ≤ Real.rpow ((n : ℝ) / L) e :=
    Real.rpow_le_rpow_of_nonpos (div_pos hnR hLR) hdiv he
  apply (hall n z).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * Real.rpow ((n : ℝ) / L) e := mul_le_mul_of_nonneg_left hpow hA.le
    _ = (A / Real.rpow (L : ℝ) e) * Real.rpow (n : ℝ) e := by
      change A * (((n : ℝ) / L) ^ e) = (A / ((L : ℝ) ^ e)) * ((n : ℝ) ^ e)
      rw [Real.div_rpow hnR.le hLR.le]
      ring

end
end ConvolutionKernel
end
end DirectedPolymer.ReferenceWalkEstimates
