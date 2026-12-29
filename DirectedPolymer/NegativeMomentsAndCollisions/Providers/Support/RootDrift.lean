module
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartFresh
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma root_drift_bound {ι : Type} [Countable ι] {Ω : Type u} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F G : MeasurableSpace Ω}
    (hF : F ≤ m) (hG : G ≤ m) (hi : Indep F G P)
    {X U : Ω → ι → ℝ} (hx : Measurable[F] X) (hu : Measurable[G] U)
    {V Z : Ω → ℝ} (hv : Measurable[F] V) (hz : Measurable[m] Z)
    (hp : ∀ᵐ z ∂P, 0 < V z)
    (hdata : ∀ᵐ z ∂P, (∀ i, 0 ≤ X z i) ∧ HasSum (X z) 1 ∧
      Z z / V z = ∑' i, X z i * U z i)
    (f : ℝ → ℝ) (hf : Measurable f) (K : ℝ≥0∞) (hk : K ≠ ∞)
    (hstep : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → HasSum a 1 →
      let S := fun z => ∑' i, a i * U z i
      (∫⁻ z, ENNReal.ofReal (f (S z)) + K * ENNReal.ofReal (Real.sqrt (S z)) ∂P) ≤ K) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt (V z)) * ENNReal.ofReal (f (Z z / V z)) ∂P) +
      K * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Z z)) ∂P) ≤
      K * (∫⁻ z, ENNReal.ofReal (Real.sqrt (V z)) ∂P) := by
  let _ : MeasurableSpace Ω := m
  let g := fun y : (ℝ × (ι → ℝ)) × (ι → ℝ) =>
    let S := ∑' i, y.1.2 i * y.2 i
    ENNReal.ofReal (Real.sqrt y.1.1) *
      (ENNReal.ofReal (f S) + K * ENNReal.ofReal (Real.sqrt S))
  have hg : Measurable g := by
    have hs : Measurable (fun y : (ℝ × (ι → ℝ)) × (ι → ℝ) =>
        ∑' i, y.1.2 i * y.2 i) :=
      Measurable.tsum fun i => ((measurable_pi_apply i).comp (measurable_snd.comp
        measurable_fst)).mul ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_fst.comp measurable_fst).sqrt.ennreal_ofReal.mul
      ((hf.comp hs).ennreal_ofReal.add (measurable_const.mul hs.sqrt.ennreal_ofReal))
  have hpair := (EndpointOverlapAndWeakDisorder.fresh_pair hF hG hi (hv.prodMk hx) hu).comp hg
  have hj : Measurable (fun z : Ω × Ω => g ((V z.1,X z.1), U z.2)) :=
    hg.comp ((((hv.prodMk hx).mono hF le_rfl).comp measurable_fst).prodMk
      ((hu.mono hG le_rfl).comp measurable_snd))
  have hvm := hv.mono hF le_rfl
  rw [← lintegral_const_mul' K _ hk, ← lintegral_const_mul' K _ hk,
    ← lintegral_add_left (show Measurable (fun z => ENNReal.ofReal (Real.sqrt (V z)) * ENNReal.ofReal (f (Z z / V z))) from
      hvm.sqrt.ennreal_ofReal.mul (hf.comp (hz.div hvm)).ennreal_ofReal)]
  calc
    _ = ∫⁻ z, g ((V z,X z), U z) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hdata,hp] with z h hpos
      simp only [g,← h.2.2,mul_add]
      congr 1
      have he : Real.sqrt (V z) * Real.sqrt (Z z / V z) = Real.sqrt (Z z) := by
        rw [← Real.sqrt_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), he]
    _ = ∫⁻ z : Ω × Ω, g ((V z.1,X z.1), U z.2) ∂P.prod P := hpair.lintegral_eq
    _ ≤ _ := by
      rw [lintegral_prod _ hj.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [hdata] with z h
      dsimp only [g]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm K]
      exact mul_le_mul_right (hstep (X z) h.1 h.2.1) _

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
