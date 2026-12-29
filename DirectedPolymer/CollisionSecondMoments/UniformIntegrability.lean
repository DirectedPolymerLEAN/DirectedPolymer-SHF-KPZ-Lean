module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

/-- A uniform finite L2 bound gives uniform integrability in L1. -/
theorem uniformIntegrable_of_uniform_eLpNorm_two_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hbound : ∀ n, eLpNorm (f n) 2 P ≤ C) :
    UniformIntegrable f 1 P := by
  constructor
  · change Tendsto _ (𝓝 0) (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (by norm_num : 0 < (1 / 2 : ℝ)))
    · intro ε
      exact bot_le
    · intro ε
      refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_
      calc
        eLpNorm (f n) 1 (P.restrict s) ≤
            eLpNorm (f n) 2 (P.restrict s) * (P s) ^ (1 / 2 : ℝ) := by
          have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
            (show (1 : ℝ≥0∞) ≤ 2 by norm_num) ((hf n).restrict (s := s))
          norm_num at h ⊢
          exact h
        _ ≤ C * ε ^ (1 / 2 : ℝ) :=
          mul_le_mul ((eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans (hbound n))
            (ENNReal.rpow_le_rpow hs (by norm_num)) bot_le bot_le
  · refine ⟨C.toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans (hbound n)

/-- The real representative retains the uniform integrability supplied by a finite
bound on the original nonnegative extended second moments. -/
theorem uniformIntegrable_toReal_of_uniform_square_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ≥0∞) (hW : ∀ n, Measurable (W n))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hbound : ∀ n, (∫⁻ η, W n η ^ 2 ∂P) ≤ C) :
    UniformIntegrable (fun n η => (W n η).toReal) 1 P := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun η => (W n η).toReal) P :=
    (hW n).ennreal_toReal.aestronglyMeasurable
  apply uniformIntegrable_of_uniform_eLpNorm_two_bound P _ hm (C ^ (1 / 2 : ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)
  intro n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hm n)]
  norm_num only [ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_trans (lintegral_mono fun η => ?_) (hbound n)
  rw [ENNReal.rpow_two, Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2

end
end DirectedPolymer.Internal.CollisionSecondMoments
