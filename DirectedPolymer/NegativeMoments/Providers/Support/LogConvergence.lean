module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

lemma log_envelope {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} {l : Ω → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : ∀ n, AEMeasurable (g n) P) (hl : AEMeasurable l P)
    (hc : ∀ᵐ z ∂P, Tendsto (fun n => g n z) atTop (𝓝 (l z)))
    (hb : (∫⁻ z, (⨆ n : ℕ, ENNReal.ofReal |g n z|) ^ q ∂P) < ∞) :
    (∀ n, MemLp (g n) (ENNReal.ofReal q) P) ∧ MemLp l (ENNReal.ofReal q) P ∧
    Tendsto (fun n => eLpNorm (g n - l) (ENNReal.ofReal q) P) atTop (𝓝 0) := by
  let M := fun z => ⨆ n, ‖g n z‖ₑ
  have hM : (∫⁻ z, M z ^ q ∂P) < ∞ := by simpa only [M, Real.enorm_eq_ofReal_abs] using hb
  have hq0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have bound (n : ℕ) (z) : ‖g n z‖ₑ ≤ M z := le_iSup (fun j => ‖g j z‖ₑ) n
  have limit : ∀ᵐ z ∂P, ‖l z‖ₑ ≤ M z := by
    filter_upwards [hc] with z hz
    exact le_of_tendsto ((continuous_enorm.tendsto _).comp hz)
      (Eventually.of_forall fun n => bound n z)
  have mem (X : Ω → ℝ) (hx : AEMeasurable X P) (h : ∀ᵐ z ∂P, ‖X z‖ₑ ≤ M z) :
      MemLp X (ENNReal.ofReal q) P := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top hx.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le]
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    exact ((lintegral_mono_ae (h.mono fun z hz => ENNReal.rpow_le_rpow hz hq.le)).trans_lt hM).ne
  refine ⟨fun n => mem _ (hg n) (ae_of_all _ (bound n)), mem _ hl limit, ?_⟩
  have ht : Tendsto (fun n => ∫⁻ z, ‖(g n - l) z‖ₑ ^ q ∂P) atTop
      (𝓝 (∫⁻ _z, (0 : ℝ≥0∞) ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence' (fun z => (2 * M z) ^ q)
    · exact fun n => ((hg n).sub hl).enorm.pow_const _
    · intro n
      filter_upwards [limit] with z hz
      apply ENNReal.rpow_le_rpow _ hq.le
      rw [Pi.sub_apply, two_mul]
      exact enorm_sub_le.trans (add_le_add (bound n z) hz)
    · simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num))]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)) hM.ne
    · filter_upwards [hc] with z hz
      have h := (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp
        ((continuous_enorm.tendsto _).comp (hz.sub (tendsto_const_nhds (x := l z))))
      simp only [sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hq] at h
      exact h
  rw [lintegral_zero] at ht
  simp only [fun n => eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top
    (show AEStronglyMeasurable (g n - l) P from ((hg n).sub hl).aestronglyMeasurable),
    ENNReal.toReal_ofReal hq.le]
  have h := (ENNReal.continuous_rpow_const (y := 1/q)).continuousAt.tendsto.comp ht
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
  exact h

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
