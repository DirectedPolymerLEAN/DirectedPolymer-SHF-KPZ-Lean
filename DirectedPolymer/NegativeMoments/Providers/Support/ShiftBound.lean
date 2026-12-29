module
public import DirectedPolymer.NegativeMoments.Providers.Support.InverseConvex
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma shifted_integral {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {X : Ω → ℝ≥0∞} (hX : Measurable X) (ht : ∀ᵐ z ∂P, X z ≠ ∞) :
    Integrable (fun z => ((X z).toReal+c)^(-r)) P ∧
    ∀ s : Set Ω, (∫⁻ z in s, (X z + ENNReal.ofReal c)^(-r) ∂P) =
      ENNReal.ofReal (∫ z in s, ((X z).toReal+c)^(-r) ∂P) := by
  have hi : Integrable (fun z => ((X z).toReal+c)^(-r)) P := by
    refine (integrable_const (μ := P) (c ^ (-r))).mono' ?_ (ae_of_all P fun z => ?_)
    · exact ((hX.ennreal_toReal.add_const c).pow_const (-r)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow_of_nonpos hc (le_add_of_nonneg_left ENNReal.toReal_nonneg) (by linarith)
  refine ⟨hi, fun s => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun z => Real.rpow_nonneg (by positivity) _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ht] with z hz
  have hn : X z + ENNReal.ofReal c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hz, ENNReal.ofReal_ne_top⟩
  have hp : 0 < X z + ENNReal.ofReal c :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) le_add_self
  rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero hp.ne' hn),
    ← ENNReal.toReal_rpow, ENNReal.toReal_add hz ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc.le]

lemma shifted_set_le {F : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ≥0∞}
    (hm : Martingale (fun i z => (W i z).toReal) F P)
    (hw : ∀ i, Measurable (W i)) (ht : ∀ i, ∀ᵐ z ∂P, W i z ≠ ∞)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {k n : ℕ} (hkn : k ≤ n) {s : Set Ω} (hs : MeasurableSet[F k] s) :
    (∫⁻ z in s, (W k z + ENNReal.ofReal c)^(-r) ∂P) ≤
      ∫⁻ z in s, (W n z + ENNReal.ofReal c)^(-r) ∂P := by
  let f := fun x : ℝ => (x+c)^(-r)
  have hl : LowerSemicontinuousOn f (Set.Ici 0) := by
    apply ContinuousOn.lowerSemicontinuousOn
    intro x hx
    exact ((continuousAt_id.add (continuousAt_const (y := c))).rpow_const
      (Or.inl (add_pos_of_nonneg_of_pos (show 0 ≤ x from hx) hc).ne')).continuousWithinAt
  have hi := fun i => shifted_integral hc hr (hw i) (ht i)
  have hj := (shift_convex hr hc).map_condExp_le (F.le k) hl
    (ae_of_all _ fun z => (show (W n z).toReal ∈ Set.Ici (0:ℝ) from ENNReal.toReal_nonneg))
    isClosed_Ici (hm.integrable n) (hi n).1
  rw [(hi k).2 s, (hi n).2 s, ← setIntegral_condExp (F.le k) (hi n).1 hs]
  apply ENNReal.ofReal_le_ofReal
  refine integral_mono_ae (hi k).1.integrableOn integrable_condExp.integrableOn ?_
  apply ae_restrict_of_ae
  filter_upwards [hj, hm.condExp_ae_eq hkn] with z hz he
  simp only [Function.comp_apply, he] at hz
  exact hz

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
