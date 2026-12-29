module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma interpolate_at_one (z : ℝ≥0∞) (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    z ^ (1+b) ≤ z + ENNReal.ofReal b * z^2 := by
  let u : ℝ≥0 := ⟨1-b, sub_nonneg.mpr hb'⟩
  let v : ℝ≥0 := ⟨b, hb⟩
  have huv : u + v = 1 := by apply NNReal.eq; change 1 - b + b = (1 : ℝ); ring
  have hv : (v : ℝ≥0∞) = ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hu : (u : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast (show u ≤ 1 by exact_mod_cast (show (u:ℝ) ≤ 1 from sub_le_self _ hb))
  have he : 1 + b = (u:ℝ) + (↑(2:ℕ) * (v:ℝ)) := by change 1 + b = 1 - b + (↑(2 : ℕ) : ℝ) * b; norm_num; ring
  rw [he, ENNReal.rpow_add_of_nonneg _ _ u.coe_nonneg (by positivity),
    ENNReal.rpow_natCast_mul]
  refine (ENNReal.geom_mean_le_arith_mean2_weighted u v z (z^2) huv).trans ?_
  rw [hv]
  exact add_le_add_left (mul_le_of_le_one_left' hu) _

lemma crossing_interpolation {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → ℝ≥0∞) (hm : AEMeasurable H P) (D : ℝ) (hD : 1 ≤ D)
    (h₁ : (∫⁻ ζ, H ζ ∂P) ≤ 1 / 2) (h₂ : (∫⁻ ζ, (H ζ)^2 ∂P) ≤ ENNReal.ofReal D) :
    let r := 1 + 1 / (4 * D)
    1 < r ∧ r < 2 ∧ (∫⁻ ζ, H ζ ^ r ∂P) ≤ 3 / 4 := by
  intro r
  let b := 1 / (4 * D)
  have hd : 0 < D := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := (div_lt_one (by positivity : 0 < 4 * D)).mpr (by linarith)
  refine ⟨by unfold r; exact lt_add_of_pos_right _ hb, by change 1 + b < 2; linarith, ?_⟩
  calc
    _ ≤ ∫⁻ ζ, H ζ + ENNReal.ofReal b * (H ζ)^2 ∂P :=
      lintegral_mono fun ζ => interpolate_at_one _ b hb.le hb'.le
    _ ≤ 1 / 2 + ENNReal.ofReal b * ENNReal.ofReal D := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add h₁ (mul_le_mul_right h₂ _)
    _ = 3 / 4 := by
      rw [← ENNReal.ofReal_mul hb.le, show b * D = 1 / 4 by unfold b; field_simp]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by norm_num)]
      norm_num [ENNReal.toReal_div]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
