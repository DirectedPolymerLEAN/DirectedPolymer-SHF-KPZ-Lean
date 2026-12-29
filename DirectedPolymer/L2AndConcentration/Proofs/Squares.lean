module
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.CollisionSecondMoments.UniformIntegrability
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.L2AndConcentration
public section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Squaring the extended seminorm restores the nonnegative integral. -/
theorem square_eLpNorm {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ η, ENNReal.ofReal ((f η) ^ 2) ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf]
  norm_num only [ENNReal.toReal_ofNat]
  rw [one_div]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_inv_natCast_pow (by decide)]
  apply lintegral_congr
  intro η
  rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem square_eLpNorm_integral {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P ^ 2 = ENNReal.ofReal (∫ η, (f η) ^ 2 ∂P) := by
  rw [square_eLpNorm hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Eventually.of_forall fun η => sq_nonneg _)]

/-- Orthogonality to the conditional expectation, in the form needed for the error. -/
theorem square_distance_add [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (k : ℕ) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hfad : StronglyMeasurable[ℱ k] f) (he : P[g | ℱ k] =ᵐ[P] f) :
    eLpNorm (g - f) 2 P ^ 2 + eLpNorm f 2 P ^ 2 = eLpNorm g 2 P ^ 2 := by
  have hfg : Integrable (f * g) P := hf.integrable_mul hg
  have hprod : (∫ η, (f * g) η ∂P) = ∫ η, f η ^ 2 ∂P := by
    rw [← integral_condExp (ℱ.le k)]
    refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hfad hfg
      (hg.integrable (by norm_num))).trans ?_)
    filter_upwards [he] with η hη
    simp only [Pi.mul_apply, hη, sq]
  have hsq : (∫ η, ((g - f) η) ^ 2 ∂P) + (∫ η, f η ^ 2 ∂P) = ∫ η, g η ^ 2 ∂P := by
    have heq : (fun η => ((g - f) η) ^ 2) =
        fun η => g η ^ 2 + f η ^ 2 - 2 * (f * g) η := by
      ext η
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    have hint : Integrable (fun η => g η ^ 2 + f η ^ 2) P := hg.integrable_sq.add hf.integrable_sq
    rw [heq, integral_sub hint (hfg.const_mul 2),
      integral_add hg.integrable_sq hf.integrable_sq, integral_const_mul, hprod]
    ring
  rw [square_eLpNorm_integral (hg.sub hf), square_eLpNorm_integral hf,
    square_eLpNorm_integral hg, ← ENNReal.ofReal_add
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _), hsq]

theorem moments_bounded_of_convergence {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (𝓝 0)) :
    (⨆ n, eLpNorm (f n) 2 P ^ 2) < ⊤ := by
  obtain ⟨b, hb⟩ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).bddAbove_range
  refine lt_of_le_of_lt (b := (ENNReal.ofReal b + eLpNorm g 2 P) ^ 2)
    (iSup_le fun n => ?_) (ENNReal.pow_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hg⟩))
  have hu : (eLpNorm (f n - g) 2 P).toReal ≤ b := hb ⟨n, rfl⟩
  have hle := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_toReal ((hf n).sub hg).ne] at hle
  have htri := eLpNorm_add_le (f := f n - g) (g := g) (μ := P) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [sub_add_cancel] at htri
  exact pow_le_pow_left₀ (by positivity) (htri.trans (add_le_add hle le_rfl)) _

end
end DirectedPolymer.Internal.L2AndConcentration
