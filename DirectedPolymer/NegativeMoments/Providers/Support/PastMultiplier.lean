module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} {F : MeasurableSpace Ω}

lemma past_multiplier (hF : F ≤ m) {Y : Ω → ℝ≥0∞} (hy : Measurable[m] Y) (C : ℝ≥0∞)
    (hc : ∀ E : Set Ω, MeasurableSet[F] E → (∫⁻ z in E, Y z ∂P) ≤ P E * C)
    {X : Ω → ℝ≥0∞} (hx : Measurable[F] X) :
    (∫⁻ z, X z * Y z ∂P) ≤ (∫⁻ z, X z ∂P) * C := by
  let _ : MeasurableSpace Ω := m
  refine Measurable.ennreal_induction (mα := F) (motive := fun f =>
    (∫⁻ z, f z * Y z ∂P) ≤ (∫⁻ z, f z ∂P) * C) ?_ ?_ ?_ hx
  · intro c s hs
    have he : (fun z => s.indicator (fun _ => c) z * Y z) = s.indicator (fun z => c * Y z) := by
      funext z
      by_cases hz : z ∈ s <;> simp [hz]
    rw [he, lintegral_indicator (hF _ hs), lintegral_indicator (hF _ hs),
      setLIntegral_const, lintegral_const_mul _ hy, mul_assoc]
    exact mul_le_mul_right (hc s hs) c
  · intro f g _ hf hg ih jh
    have hf' : Measurable f := hf.mono hF le_rfl
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (f := fun z => f z * Y z) (hf'.mul hy), lintegral_add_left hf', add_mul]
    exact add_le_add ih jh
  · intro f hf hm ih
    have hf' (n) : Measurable (f n) := (hf n).mono hF le_rfl
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun n z => f n z * Y z) (fun n => (hf' n).mul hy) (fun i j h z => mul_le_mul_left (hm h z) _),
      lintegral_iSup hf' hm, ENNReal.iSup_mul]
    exact iSup_mono ih

lemma multiply_conditional_bound [IsProbabilityMeasure P] (hF : F ≤ m)
    {R : Ω → ℝ} (hr : Measurable[m] R) (hp : ∀ z, 0 ≤ R z)
    (hi : Integrable R P) (c : ℝ) (hc : ∀ᵐ z ∂P, (P[R | F]) z ≤ c)
    {X : Ω → ℝ≥0∞} (hx : Measurable[F] X)
    {E : Set Ω} (he : MeasurableSet[F] E) :
    (∫⁻ z in E, X z * ENNReal.ofReal (R z) ∂P) ≤ (∫⁻ z in E, X z ∂P) * ENNReal.ofReal c := by
  rw [← lintegral_indicator (hF _ he), ← lintegral_indicator (hF _ he)]
  have heq : E.indicator (fun z => X z * ENNReal.ofReal (R z)) =
      fun z => E.indicator X z * ENNReal.ofReal (R z) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [heq]
  let _ : MeasurableSpace Ω := m
  refine past_multiplier (m := m) (P := P) hF hr.ennreal_ofReal _ ?_ (hx.indicator he)
  intro s hs
  have hle : (∫ z in s, R z ∂P) ≤ ∫ _ in s, c ∂P := by
    rw [← setIntegral_condExp hF hi hs]
    exact integral_mono_ae integrable_condExp.integrableOn (integrable_const c) (ae_restrict_of_ae hc)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hp)]
  apply (ENNReal.ofReal_le_ofReal hle).trans_eq
  rw [setIntegral_const, smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
