module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelCoordinateProduct
public import DirectedPolymer.Foundations.LatticeSite
import Mathlib.Tactic

/-! Translation and an injective change of integer coordinates preserve the
coordinate-product concentration estimate. -/

open scoped BigOperators Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section
noncomputable section

@[expose] def smoothingKernel {d : ℕ+} {k : ℕ}
    (φ : (Fin k → ℤ) →+ LatticeSite d) (b : LatticeSite d) :
    FiniteKernel (LatticeSite d) :=
  AddMonoidAlgebra.single b (1 : ℝ) * kernelMap φ (coordinateProductKernel (Fin k))

theorem smoothingKernel_nonneg {d : ℕ+} {k : ℕ}
    (φ : (Fin k → ℤ) →+ LatticeSite d) (hφ : Function.Injective φ) (b : LatticeSite d) :
    ∀ z, 0 ≤ (smoothingKernel φ b).coeff z := by
  exact finiteKernel_mul_nonneg _ _ (finiteKernel_single_nonneg b zero_le_one)
    (kernelMap_nonneg φ hφ _ (coordinateProductKernel_nonneg (Fin k)))

@[simp] theorem smoothingKernel_mass {d : ℕ+} {k : ℕ}
    (φ : (Fin k → ℤ) →+ LatticeSite d) (b : LatticeSite d) :
    kernelMass (smoothingKernel φ b) = 1 := by
  rw [smoothingKernel, map_mul, kernelMass_single, kernelMass_kernelMap,
    coordinateProductKernel_mass, mul_one]

theorem smoothingKernel_pow_le {d : ℕ+} {k : ℕ}
    (φ : (Fin k → ℤ) →+ LatticeSite d) (hφ : Function.Injective φ)
    (b : LatticeSite d) (n : ℕ) (z : LatticeSite d) :
    (smoothingKernel φ b ^ n).coeff z ≤ normalizedCentralBinomial (n / 2) ^ k := by
  rw [smoothingKernel, mul_pow, ← map_pow, AddMonoidAlgebra.single_pow, one_pow, mul_comm]
  have h := finiteKernel_mul_le_mass
    (kernelMap φ (coordinateProductKernel (Fin k) ^ n))
    (AddMonoidAlgebra.single (n • b) (1 : ℝ))
    (normalizedCentralBinomial (n / 2) ^ k)
    (kernelMap_le φ hφ (coordinateProductKernel (Fin k) ^ n) _
      (pow_nonneg (normalizedCentralBinomial_nonneg _) k)
      (by simpa only [Fintype.card_fin] using coordinateProductKernel_pow_le (Fin k) n))
    (finiteKernel_single_nonneg _ zero_le_one) z
  simpa only [kernelMass_single, mul_one] using h

theorem smoothingKernel_product {d : ℕ+} {k : ℕ}
    (φ : (Fin k → ℤ) →+ LatticeSite d) (c : Fin k → LatticeSite d) :
    (∏ i : Fin k, AddMonoidAlgebra.single (c i) (1 : ℝ) * kernelMap φ (axisKernel i)) =
      smoothingKernel φ (∑ i : Fin k, c i) := by
  rw [Finset.prod_mul_distrib, AddMonoidAlgebra.prod_single, smoothingKernel,
    coordinateProductKernel, map_prod]
  simp only [Finset.prod_const_one]

end
end
end DirectedPolymer.ReferenceWalkEstimates
