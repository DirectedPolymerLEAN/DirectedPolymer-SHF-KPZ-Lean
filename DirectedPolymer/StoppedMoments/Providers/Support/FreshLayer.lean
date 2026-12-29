module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.LayerEstimate
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSetup
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

open EndpointOverlapAndWeakDisorder
lemma fresh_layer_test {ι : Type} [Countable ι] {Ω : Type u} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F G : MeasurableSpace Ω}
    (hF : F ≤ m) (hG : G ≤ m) (hi : Indep F G P)
    {X U : Ω → ι → ℝ} (hx : Measurable[F] X) (hu : Measurable[G] U)
    {V Z : Ω → ℝ} (hv : Measurable[F] V) (hp : ∀ᵐ ζ ∂P, 0 < V ζ)
    (hdata : ∀ᵐ ζ ∂P, (∀ i, 0 ≤ X ζ i) ∧ HasSum (X ζ) 1 ∧
      Z ζ / V ζ = ∑' i, X ζ i * U ζ i)
    {E : Set Ω} (he : MeasurableSet[F] E)
    {A b : ℝ} (ha : 0 ≤ b) (hle : ∀ ζ ∈ E, V ζ ≤ A)
    (hstep : ∀ (a : ι → ℝ) (s : ℝ), (∀ i, 0 ≤ a i) → HasSum a s → s ≤ A →
      (∫⁻ ζ, ENNReal.ofReal (crossingTest b (∑' i, a i * U ζ i)) ∂P) ≤
        ENNReal.ofReal (crossingTest b s)) :
    (∫⁻ ζ in E, ENNReal.ofReal (crossingTest b (Z ζ)) ∂P) ≤
      ∫⁻ ζ in E, ENNReal.ofReal (crossingTest b (V ζ)) ∂P := by
  let _ : MeasurableSpace Ω := m
  let a := fun ζ i => E.indicator V ζ * X ζ i
  have hma : Measurable[F] a := by
    let _ : MeasurableSpace Ω := F
    exact Measurable.of_eval fun i => (hv.indicator he).mul ((measurable_pi_apply i).comp hx)
  let g := fun z : (ι → ℝ) × (ι → ℝ) =>
    ENNReal.ofReal (crossingTest b (∑' i, z.1 i * z.2 i))
  have hg : Measurable g := (test_measurable b).ennreal_ofReal.comp (Measurable.tsum fun i =>
    ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
  have hpair := (fresh_pair hF hG hi hma hu).comp hg
  have hj : Measurable (fun z : Ω × Ω => g (a z.1, U z.2)) :=
    hg.comp (((hma.mono hF le_rfl).comp measurable_fst).prodMk
      ((hu.mono hG le_rfl).comp measurable_snd))
  have hzero : crossingTest b 0 = 0 := by rw [test_low ha]; ring
  rw [← lintegral_indicator (hF _ he), ← lintegral_indicator (hF _ he)]
  calc
    _ = ∫⁻ ζ, g (a ζ, U ζ) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hdata,hp] with ζ h hpos
      by_cases hz : ζ ∈ E
      · simp only [g,a,Set.indicator_of_mem hz,mul_assoc,tsum_mul_left,
          ← h.2.2,mul_div_cancel₀ _ hpos.ne']
      · simp [g,a,Set.indicator_of_notMem hz,hzero]
    _ = ∫⁻ z : Ω × Ω, g (a z.1, U z.2) ∂P.prod P := hpair.lintegral_eq
    _ ≤ _ := by
      rw [lintegral_prod _ hj.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [hdata,hp] with ζ h hpos
      by_cases hz : ζ ∈ E
      · rw [Set.indicator_of_mem hz]
        refine hstep (a ζ) (V ζ) (fun i => ?_) ?_ (hle ζ hz)
        · exact mul_nonneg (by simpa [hz] using hpos.le : 0 ≤ E.indicator V ζ) (h.1 i)
        · simpa only [a,Set.indicator_of_mem hz,mul_one] using h.2.1.mul_left (V ζ)
      · simp [g,a,Set.indicator_of_notMem hz,hzero]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
