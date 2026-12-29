module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Higher absolute moments and uniform integrability. Adapted from the private
Path Overlap proof `Internal/StrongDisorderThreshold/HigherMomentUniformIntegrability.lean`
(12 December 2026), using Mathlib's restriction-measure Lp estimate.
The adaptation permits an arbitrary index set and an arbitrary finite measure,
and uses extended absolute moments instead of a nonnegative real-valued family.
The library has no dependency on the manuscript package.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments
public section

theorem uniformIntegrable_of_uniform_eLpNorm_bound
    {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ι → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (q : ℝ) (hq : 1 < q) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ i, eLpNorm (f i) (ENNReal.ofReal q) P ≤ B) :
    UniformIntegrable f 1 P := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hδ : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  constructor
  · change Tendsto _ (𝓝 0) (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hB hδ)
    · intro ε
      exact bot_le
    · intro ε
      refine iSup_le fun i => iSup_le fun s => iSup_le fun hs => ?_
      calc
        eLpNorm (f i) 1 (P.restrict s) ≤
            eLpNorm (f i) (ENNReal.ofReal q) (P.restrict s) *
              (P s) ^ (1 - q⁻¹) := by
          have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
            ((hf i).restrict (s := s))
          simpa only [ENNReal.toReal_one, one_div, inv_one, ENNReal.toReal_ofReal hq0,
            Measure.restrict_apply_univ] using h
        _ ≤ B * ε ^ (1 - q⁻¹) :=
          mul_le_mul ((eLpNorm_mono_measure (f i) Measure.restrict_le_self).trans (hbound i))
            (ENNReal.rpow_le_rpow hs hδ.le) bot_le bot_le
  · have hfinite : B * (P Set.univ) ^ (1 - q⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top hB
        (ENNReal.rpow_ne_top_of_nonneg hδ.le (measure_ne_top P Set.univ))
    refine ⟨(B * (P Set.univ) ^ (1 - q⁻¹)).toNNReal, fun i => ?_⟩
    rw [ENNReal.coe_toNNReal hfinite]
    calc
      eLpNorm (f i) 1 P ≤
          eLpNorm (f i) (ENNReal.ofReal q) P * (P Set.univ) ^ (1 - q⁻¹) := by
        simpa only [ENNReal.toReal_one, one_div, inv_one, ENNReal.toReal_ofReal hq0] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hf i)
      _ ≤ _ := mul_le_mul (hbound i) le_rfl bot_le bot_le

theorem absolute_moments_uniformIntegrable
    {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ι → Ω → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (q : ℝ) (hq : 1 < q) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ i, (∫⁻ z, ‖f i z‖ₑ ^ q ∂P) ≤ C) :
    UniformIntegrable f 1 P := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  apply uniformIntegrable_of_uniform_eLpNorm_bound P f hf q hq (C ^ q⁻¹)
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq0) hC)
  intro i
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)))
    ENNReal.ofReal_ne_top (hf i)]
  simpa only [ENNReal.toReal_ofReal hq0, one_div] using
    ENNReal.rpow_le_rpow (hbound i) (inv_nonneg.mpr hq0)

theorem mean_one_not_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hmean : ∀ n, (∫ z, f n z ∂P) = 1)
    (q : ℝ) (hq : 1 < q) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ∀ n, (∫⁻ z, ‖f n z‖ₑ ^ q ∂P) ≤ C) :
    ¬ (∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 0)) := by
  intro hlim
  have hui := absolute_moments_uniformIntegrable P f hf q hq C hC hbound
  have hint (n : ℕ) : Integrable (f n) P := memLp_one_iff_integrable.mp (hui.memLp n)
  have hl1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf
    (memLp_one_iff_integrable.mpr (integrable_zero Ω ℝ P)) hui.1 hlim
  have hc := tendsto_integral_of_L1' (fun _ : Ω => (0 : ℝ))
    (Filter.Eventually.of_forall hint) hl1
  simp only [hmean, integral_zero] at hc
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc)

end
end DirectedPolymer.Internal.HigherMoments
