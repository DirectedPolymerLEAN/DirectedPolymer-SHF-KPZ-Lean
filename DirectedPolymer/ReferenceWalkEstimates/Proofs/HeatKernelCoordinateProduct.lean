module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelFiniteKernels
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelBinomialBounds
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Adapted from `CoordinateProduct.lean` in the full-path overlap formalization.
The argument for `Fin d` extends here to an arbitrary finite index type.
See docs/SOURCES.md for the earlier implementation. -/

open scoped BigOperators
namespace DirectedPolymer.ReferenceWalkEstimates
public section

@[expose] noncomputable def axisKernel {ι : Type*} [DecidableEq ι] (i : ι) :
    FiniteKernel (ι → ℤ) :=
  (1 / 2 : ℝ) • (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1 +
    AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)

theorem axisKernel_nonneg {ι : Type*} [DecidableEq ι] (i : ι) :
    ∀ x, 0 ≤ (axisKernel i).coeff x := by
  unfold axisKernel
  apply finiteKernel_smul_nonneg _ (by norm_num)
  apply finiteKernel_add_nonneg
  · exact finiteKernel_single_nonneg _ zero_le_one
  · exact finiteKernel_single_nonneg _ zero_le_one

theorem axisKernel_mass {ι : Type*} [DecidableEq ι] (i : ι) : kernelMass (axisKernel i) = 1 := by
  simp only [axisKernel, kernelMass_smul, map_add, kernelMass_single]
  norm_num

theorem axisKernel_pow {ι : Type*} [DecidableEq ι] (i : ι) (n : ℕ) :
    axisKernel i ^ n = ∑ r : Fin (n + 1),
      AddMonoidAlgebra.single (Pi.single i (2 * (r : ℤ) - (n : ℤ)))
        ((n.choose (r : ℕ) : ℝ) / 2 ^ n) := by
  classical
  rw [axisKernel, smul_pow, add_pow, Finset.sum_range, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single, one_mul, add_zero, AddMonoidAlgebra.smul_single,
    smul_eq_mul]
  congr 1
  · ext j
    change (r : ℕ) • ((Pi.single i (1 : ℤ) : (ι → ℤ)) j) +
      (n - (r : ℕ)) • ((Pi.single i (-1 : ℤ) : (ι → ℤ)) j) =
      (Pi.single i (2 * (r : ℤ) - (n : ℤ)) : (ι → ℤ)) j
    simp only [Pi.single_apply, nsmul_eq_mul]
    have hr : (r : ℕ) ≤ n := by omega
    rw [Nat.cast_sub hr]
    split_ifs <;> ring
  · rw [one_div, div_eq_mul_inv, inv_pow]
    ring

theorem evenBinomialWeight_le_central (m r : ℕ) :
    ((2 * m).choose r : ℝ) / 2 ^ (2 * m) ≤ normalizedCentralBinomial m := by
  have hp : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [hp, normalizedCentralBinomial]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_centralBinom r m)
    (by positivity)


@[expose] noncomputable def coordinateProductKernel (ι : Type*) [Fintype ι] [DecidableEq ι] :
    FiniteKernel (ι → ℤ) := ∏ i : ι, axisKernel i

theorem coordinateProductKernel_nonneg (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ x, 0 ≤ (coordinateProductKernel ι).coeff x := by
  exact finiteKernel_prod_nonneg Finset.univ axisKernel (fun i _ => axisKernel_nonneg i)

theorem coordinateProductKernel_mass (ι : Type*) [Fintype ι] [DecidableEq ι] :
    kernelMass (coordinateProductKernel ι) = 1 := by
  simp only [coordinateProductKernel, map_prod, axisKernel_mass, Finset.prod_const_one]

theorem coordinateProductKernel_pow (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    coordinateProductKernel ι ^ n = ∑ r : ι → Fin (n + 1),
      AddMonoidAlgebra.single (fun i => 2 * (r i : ℤ) - (n : ℤ))
        (∏ i : ι, ((n.choose (r i : ℕ) : ℝ) / 2 ^ n)) := by
  classical
  rw [coordinateProductKernel, ← Finset.prod_pow]
  simp_rw [axisKernel_pow]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  ext j
  simp only [Finset.sum_apply, Pi.single_apply]
  simp

theorem coordinateProductPosition_injective (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Function.Injective (fun r : ι → Fin (n + 1) =>
      (fun i => 2 * (r i : ℤ) - (n : ℤ) : (ι → ℤ))) := by
  intro r s h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp only at hi
  omega

theorem coordinateProductKernel_even_le (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) (x : (ι → ℤ)) :
    (coordinateProductKernel ι ^ (2 * m)).coeff x ≤ normalizedCentralBinomial m ^ Fintype.card ι := by
  classical
  rw [coordinateProductKernel_pow]
  apply finiteKernel_coeff_sum_single_le _ (coordinateProductPosition_injective ι (2 * m)) _ _
    (pow_nonneg (normalizedCentralBinomial_nonneg m) (Fintype.card ι))
  intro r
  calc
    _ ≤ ∏ _i : ι, normalizedCentralBinomial m := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      · intro i _
        exact evenBinomialWeight_le_central m (r i)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

theorem coordinateProductKernel_pow_le (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (x : (ι → ℤ)) :
    (coordinateProductKernel ι ^ n).coeff x ≤ normalizedCentralBinomial (n / 2) ^ Fintype.card ι := by
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  conv_lhs => rw [hn, pow_add]
  have h := finiteKernel_mul_le_mass (coordinateProductKernel ι ^ (2 * (n / 2)))
    (coordinateProductKernel ι ^ (n % 2)) (normalizedCentralBinomial (n / 2) ^ Fintype.card ι)
    (coordinateProductKernel_even_le ι (n / 2))
    (finiteKernel_pow_nonneg _ (coordinateProductKernel_nonneg ι) (n % 2)) x
  simpa only [map_pow, coordinateProductKernel_mass, one_pow, mul_one] using h


end
end DirectedPolymer.ReferenceWalkEstimates
