module

public import DirectedPolymer.FreeEnergy.Proofs.FractionalMoments.BlockMoments
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

variable {Ω : Type*} [MeasurableSpace Ω] {S : Type*} [Countable S] {ι : Type u} [Countable ι]

/-- Hölder for extended nonnegative integrals. Only the weight must be positive and finite. -/
theorem weighted_power_bound (P : Measure Ω) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (g : Ω → ℝ) (hg : Measurable g) (hpos : ∀ η, 0 < g η)
    (V : Ω → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ η, V η ^ θ ∂P) ≤
      (∫⁻ η, ENNReal.ofReal (g η) * V η ∂P) ^ θ *
      (∫⁻ η, ENNReal.ofReal (g η) ^ (-θ / (1 - θ)) ∂P) ^ (1 - θ) := by
  have h := sub_pos.mpr hθ1
  refine le_trans ?_ (ENNReal.lintegral_mul_norm_pow_le
    (hg.ennreal_ofReal.mul hV).aemeasurable
    (hg.ennreal_ofReal.pow_const (-θ / (1 - θ))).aemeasurable
    hθ.le h.le (add_sub_cancel _ _))
  apply lintegral_mono
  intro η
  change V η ^ θ ≤ (ENNReal.ofReal (g η) * V η) ^ θ *
    (ENNReal.ofReal (g η) ^ (-θ / (1 - θ))) ^ (1 - θ)
  rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ h.ne', ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
    mul_comm _ (V η ^ θ), mul_assoc, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.mpr (hpos η)).ne' ENNReal.ofReal_ne_top,
    add_neg_cancel, ENNReal.rpow_zero, mul_one]

/-- Mix the starting points of one cell with arbitrary nonnegative coefficients. -/
theorem weighted_mixture (P : Measure Ω) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (g : Ω → ℝ) (hg : Measurable g) (hpos : ∀ η, 0 < g η)
    (C A : ℝ≥0∞) (b : S → ℝ≥0∞) (Y : S → Ω → ℝ≥0∞)
    (hY : ∀ x, Measurable (Y x))
    (hc : (∫⁻ η, ENNReal.ofReal (g η) ^ (-θ / (1 - θ)) ∂P) ≤ C)
    (ha : ∀ x, (∫⁻ η, ENNReal.ofReal (g η) * Y x η ∂P) ≤ A) :
    (∫⁻ η, (∑' x, b x * Y x η) ^ θ ∂P) ≤
      ((∑' x, b x) ^ θ * C ^ (1 - θ)) * A ^ θ := by
  have hm (x : S) : Measurable (fun η => ENNReal.ofReal (g η) * Y x η) := hg.ennreal_ofReal.mul (hY x)
  have hw : (∫⁻ η, ENNReal.ofReal (g η) * (∑' x, b x * Y x η) ∂P) ≤ (∑' x, b x) * A := by
    calc
      _ = ∫⁻ η, ∑' x, b x * (ENNReal.ofReal (g η) * Y x η) ∂P := by
        apply lintegral_congr
        intro η
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => mul_left_comm _ _ _
      _ = ∑' x, ∫⁻ η, b x * (ENNReal.ofReal (g η) * Y x η) ∂P :=
        lintegral_tsum fun x => (measurable_const.mul (hm x)).aemeasurable
      _ ≤ ∑' x, b x * A := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [lintegral_const_mul _ (hm x)]
        exact mul_le_mul' le_rfl (ha x)
      _ = _ := ENNReal.tsum_mul_right
  refine (weighted_power_bound P θ hθ hθ1 g hg hpos _
    (Measurable.tsum fun x => measurable_const.mul (hY x))).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hw hθ.le)
    (ENNReal.rpow_le_rpow hc (sub_nonneg.mpr hθ1.le))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, mul_right_comm]

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
