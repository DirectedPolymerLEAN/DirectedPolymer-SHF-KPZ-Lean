/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.WalkPinningTwoStepTiltGreenFunctionDecrease.
Original source fingerprint: 5d14fa18d96d5f7f4dc821dd02a71b7d98fb403e0e58b788e6e1b6da1a49fc6a.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltOddStartGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.TwoStepTilt.PairKernelHolding
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.TwoStepTilt.GreenSums
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.FiniteKernelGreenBounds
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
open Auxiliary
public section

theorem walk_pinning_two_step_tilt_green_functions_decrease :
    ∀ {d : ℕ} (hd : 0 < d) (_hd4 : 4 ≤ d),
    ∃ c : ℝ, 0 < c ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
          t < δ →
            (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal <
                (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ∧
              (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ≤
                (1 - c * t) * (walkCollisionGreenFunction hd).toReal := by
  intro d hd hd4
  have hd3 : 3 ≤ d := Nat.le_trans (Nat.le_succ 3) hd4
  let μ := simpleWalkKernel hd
  let B := μ ^ 2 * twoStepTiltDifferenceKernel d
  let J := μ ^ 2 + μ ^ 4
  let η : ℝ := (μ ^ 4).coeff 0 / 2
  let g : ℝ := (walkCollisionGreenFunction hd).toReal
  let c : ℝ := (η / 2 * (J * B).coeff 0) / g
  let v : Fin d → FiniteKernel (LatticeSite d) := fun i =>
    ((2 * (d : ℝ))⁻¹) • (μ * twoStepTiltAxisDifference i)
  let w : Fin d × Bool → FiniteKernel (LatticeSite d) := fun i =>
    ((2 * (d : ℝ))⁻¹) • (μ ^ (if i.2 then 2 else 3) * twoStepTiltAxisDifference i.1)
  have hη0 : 0 < η := twoStepTilt_holding_constant_pos hd
  have hg : 0 < g := walkCollisionGreenFunction_toReal_pos hd hd3
  have hB0 : 0 < B.coeff 0 := twoStepTiltBlockDifference_coeff_zero_pos hd
  have hJB0 : 0 < (J * B).coeff 0 := twoStepTiltGreenDifference_coeff_zero_pos hd
  have hv : B = ∑ i : Fin d, v i * kernelReflect (v i) :=
    twoStepTiltBlockDifference_square_sum hd
  have hw : J * B = ∑ i : Fin d × Bool, w i * kernelReflect (w i) := by
    simpa only [w, μ, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, ite_false, ite_true] using twoStepTiltGreenDifference_square_sum hd
  have hc : 0 < c := div_pos (mul_pos (div_pos hη0 (by norm_num)) hJB0) hg
  refine ⟨c, hc, 1, zero_lt_one, ?_⟩
  intro t ht htd _hsmall
  let H := twoStepTiltBlockKernel hd t
  have hH : ∀ x, 0 ≤ H.coeff x := twoStepTiltBlockKernel_nonneg hd t ht.le htd
  have hmH : kernelMass H = 1 := twoStepTiltBlockKernel_mass hd t
  have hHs : kernelReflect H = H := twoStepTiltBlockKernel_reflect hd t
  have hη : η ≤ H.coeff 0 := twoStepTiltBlockKernel_holding_lower hd t ht.le htd
  have hPQ : μ ^ 4 - H = t • B := twoStepTiltBlockKernel_affine hd t
  have hOdd : Summable (fun m : ℕ => (J * H ^ m).coeff 0) :=
    twoStepTilt_oddGreen_summable hd hd3 t ht.le htd
  have hEven : Summable (fun m : ℕ => ((1 + μ ^ 2) * H ^ m).coeff 0) :=
    twoStepTilt_evenGreen_summable hd hd3 t ht.le htd
  have hOrig : Summable (fun m : ℕ => (J * (μ ^ 4) ^ m).coeff 0) :=
    originalCollisionGreen_block_summable hd hd3
  have hdef := finiteKernel_green_deficit Finset.univ w J μ H B
    (simpleWalkKernel_nonneg hd) (simpleWalkKernel_mass hd) (kernelReflect_simpleWalkKernel hd)
    hH hmH hHs t η ht.le hη0.le hη hPQ hw hOrig hOdd
  have hord := finiteKernel_green_strict_order Finset.univ v (μ ^ 2) (μ ^ 4) H B
    (finiteKernel_pow_nonneg _ (simpleWalkKernel_nonneg hd) 4)
    hH hmH hHs t η ht hη0 hη hPQ hv hB0 hOdd hEven
  constructor
  · rw [twoStepTilt_evenGreen_tsum hd hd3 t ht.le htd,
      twoStepTilt_oddGreen_tsum hd hd3 t ht.le htd]
    exact hord
  · have hlinear : (t * η / 2) * (J * B).coeff 0 ≤
        g - (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal := by
      rw [twoStepTilt_oddGreen_tsum hd hd3 t ht.le htd]
      dsimp only [g]
      rw [originalCollisionGreen_block_tsum hd hd3]
      exact hdef
    have hcg : c * g = η / 2 * (J * B).coeff 0 := div_mul_cancel₀ _ hg.ne'
    change (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ≤ (1 - c * t) * g
    calc
      _ ≤ g - (t * η / 2) * (J * B).coeff 0 := by linarith only [hlinear]
      _ = g - t * (c * g) := by rw [hcg]; ring
      _ = (1 - c * t) * g := by ring

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
