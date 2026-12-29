module

public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.UniformIntegrability
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.FractionalMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The generic supremum argument is the dominated-convergence argument already used in
Path Overlap's FirstMomentSuprema; this module has no dependency on the paper. -/
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.MartingaleLimits
public section

theorem not_integrable_envelope_of_integral_one_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hmean : ∀ n, (∫ z, f n z ∂P) = 1)
    (hlim : ∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 (0 : ℝ)))
    (g : Ω → ℝ) (hdom : ∀ n, ∀ᵐ z ∂P, ‖f n z‖ ≤ g z) : ¬ Integrable g P := by
  intro hg
  have hconv := tendsto_integral_of_dominated_convergence g
    (fun n => (hf n).aestronglyMeasurable) hg hdom hlim
  simp only [integral_zero] at hconv
  have heq : (fun n => ∫ z, f n z ∂P) = fun _ : ℕ => (1 : ℝ) := funext hmean
  rw [heq] at hconv
  have hzero : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconv
  exact one_ne_zero hzero

theorem lintegral_iSup_ofReal_eq_top_of_integral_one_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hfn : ∀ n z, 0 ≤ f n z)
    (hmean : ∀ n, (∫ z, f n z ∂P) = 1)
    (hlim : ∀ᵐ z ∂P, Tendsto (fun n => f n z) atTop (𝓝 (0 : ℝ))) :
    (∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (f n z) ∂P) = ⊤ := by
  by_contra hfinite
  let F := fun z => ⨆ n : ℕ, ENNReal.ofReal (f n z)
  have hFm : AEMeasurable F P := AEMeasurable.iSup (fun n => (hf n).aemeasurable.ennreal_ofReal)
  have hFtop : ∀ᵐ z ∂P, F z < ⊤ := ae_lt_top' hFm hfinite
  have hFi : Integrable (fun z => (F z).toReal) P := integrable_toReal_of_lintegral_ne_top hFm hfinite
  apply not_integrable_envelope_of_integral_one_tendsto_zero P f hf hmean hlim
    (fun z => (F z).toReal) _ hFi
  intro n
  filter_upwards [hFtop] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (hfn n z)]
  have h := ENNReal.toReal_mono hz.ne (le_iSup (fun k : ℕ => ENNReal.ofReal (f k z)) n)
  simpa only [ENNReal.toReal_ofReal (hfn n z)] using h


theorem normalizedPointToPlanePartitionFunction_strong_disorder_consequences : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (hStrong : ∀ᵐ η ∂P, Tendsto (fun n : ℕ => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x)
    atTop (𝓝 (0 : ℝ≥0∞))),
  (¬ UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P) ∧
  (∫⁻ η, ⨆ n : ℕ, normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x ∂P) = ∞ ∧
  ∀ (θ : ℝ), 0 < θ → θ < 1 →
    Tendsto (fun n : ℕ => ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) atTop (𝓝 0)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x hStrong
  let W := fun (n : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  let L := fun η : Ω => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  have hm (n : ℕ) := normalizedPointToPlanePartitionFunction_first_moment
    p ν β hExp P ω hMeas hIndep hLaw 0 n (Nat.zero_le n) x
  have hr := real_first_moments W (fun n => (hm n).1) (fun n => (hm n).2.1)
  have hLzero : ∀ᵐ η ∂P, L η = 0 := by
    filter_upwards [hStrong] with η hη
    exact hη.liminf_eq
  have hmeanL : (∫⁻ η, L η ∂P) = 0 := by
    rw [lintegral_congr_ae hLzero, lintegral_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro hui
    have h := (normalizedPointToPlanePartitionFunction_uniformIntegrable_iff
      p ν β hExp P ω hMeas hIndep hLaw x).2.mp hui
    change (∫⁻ η, L η ∂P) = 1 at h
    rw [hmeanL] at h
    exact zero_ne_one h
  · have hzero : ∀ᵐ η ∂P, Tendsto (fun n => (W n η).toReal) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hStrong] with η hη
      simpa only [ENNReal.toReal_zero, Function.comp_def, W] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hη
    have hsup := lintegral_iSup_ofReal_eq_top_of_integral_one_tendsto_zero P
      (fun n η => (W n η).toReal) hr.1 (fun _ _ => ENNReal.toReal_nonneg) hr.2.1 hzero
    have heq : (fun η => ⨆ n : ℕ, ENNReal.ofReal (W n η).toReal) =ᵐ[P]
        (fun η => ⨆ n : ℕ, W n η) := by
      filter_upwards [ae_all_iff.mpr hr.2.2] with η hη
      exact iSup_congr (fun n => ENNReal.ofReal_toReal (hη n))
    change (∫⁻ η, ⨆ n : ℕ, W n η ∂P) = ∞
    rw [← lintegral_congr_ae heq]
    exact hsup
  · intro θ hθ0 hθ1
    have hc := normalizedPointToPlanePartitionFunction_fractional_moments_tendsto
      p ν β hExp P ω hMeas hIndep hLaw x θ hθ0 hθ1
    have hz : (fun η => (L η)^θ) =ᵐ[P] (fun _ => (0 : ℝ≥0∞)) := by
      filter_upwards [hLzero] with η hη
      rw [hη, ENNReal.zero_rpow_of_pos hθ0]
    have hpow : (∫⁻ η, (L η)^θ ∂P) = 0 := by
      rw [lintegral_congr_ae hz, lintegral_zero]
    have ht := hc.2.2.2
    change Tendsto (fun n : ℕ => ∫⁻ η, (W n η)^θ ∂P) atTop
      (𝓝 (∫⁻ η, (L η)^θ ∂P)) at ht
    rw [hpow] at ht
    exact ht

end
end DirectedPolymer.Internal.MartingaleLimits
