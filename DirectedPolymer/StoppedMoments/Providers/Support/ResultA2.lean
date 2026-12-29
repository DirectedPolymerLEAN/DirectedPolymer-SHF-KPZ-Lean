module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.Cutoff
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultA1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem A2 : (
∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (hNonneg : ∀ᵐ y ∂μ, 0 ≤ y) (hMean : (∫ y, y ∂μ) = 1)
  (hTwo : MemLp (id : ℝ → ℝ) 2 μ)
  (c : ℝ) (hc : 0 < c) (hc' : c < 1),
  ∃ K : ℝ, 1 ≤ K ∧ ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (Y : ι → Ω → ℝ)
  (hPair : Pairwise (fun i j => IndepFun (Y i) (Y j) P))
  (hLaw : ∀ i, IdentDistrib (Y i) id P μ)
  (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hSum : Summable a),
  let s := ∑' i, a i
  let S := fun ζ => ∑' i, a i * Y i ζ
  (∫ ζ in {ζ | K * s < S ζ}, (S ζ)^2 ∂P) ≤
    c * ∫ ζ, (S ζ - s)^2 ∂P
) := by
  intro μ hμ hn hm h₂ c hc hc'
  obtain ⟨L,hL,hcut⟩ := choose_cutoff hn hm h₂ hc
  let f : ℝ → ℝ := fun y => max (y-L) 0
  have hfm : Measurable f := by unfold f; fun_prop
  have hfn (y) : 0 ≤ f y := le_max_right _ _
  have hle : ∀ᵐ y ∂μ, f y ≤ y := hn.mono fun y hy => max_le (by linarith) hy
  have hf : MemLp f 2 μ := by
    refine h₂.mono hfm.aestronglyMeasurable ?_
    filter_upwards [hn,hle] with y hy hy'
    simpa only [id_eq, Real.norm_of_nonneg (hfn y), Real.norm_of_nonneg hy]
  let b := ∫ y, f y ∂μ
  have hb : b ≤ 1 :=
    (integral_mono_ae (hf.integrable (by norm_num)) (h₂.integrable (by norm_num)) hle).trans_eq hm
  have hv : 4 * variance f μ ≤ c * variance id μ :=
    (mul_le_mul_of_nonneg_left (variance_le_expectation_sq hf.aestronglyMeasurable)
      (by norm_num : (0:ℝ) ≤ 4)).trans hcut
  let K := 2 * (L+1)
  refine ⟨K, by unfold K; linarith, ?_⟩
  intro ι hι Ω m P hP Y hp hl a ha hs s S
  obtain ⟨hconv, hS, _, hvar⟩ := A1 μ hn hm h₂ P Y hp hl a ha hs
  let T := fun ζ => ∑' i, a i * f (Y i ζ)
  obtain ⟨hconv',hT,_,hvar'⟩ := weighted_sum_variance
    (f := f) (Y := fun i => f ∘ Y i) (ae_of_all μ hfn) hf
    (fun _ _ hij => (hp hij).comp hfm hfm) (fun i => (hl i).comp hfm) a ha hs
  have hs0 : 0 ≤ s := tsum_nonneg ha
  have hSt : ∀ᵐ ζ ∂P, S ζ ≤ s * L + T ζ := by
    filter_upwards [hconv,hconv'] with ζ hz hz'
    refine hasSum_le (fun i => ?_) hz.hasSum ((hs.hasSum.mul_right L).add hz'.hasSum)
    change a i * Y i ζ ≤ a i * L + a i * f (Y i ζ)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by unfold f; linarith [le_max_left (Y i ζ-L) 0]) (ha i)
  let E := {ζ | K * s < S ζ}
  have hE : NullMeasurableSet E P := nullMeasurableSet_lt aemeasurable_const hS.aemeasurable
  have hTi : Integrable (fun ζ => (T ζ - s*b)^2) P := (hT.sub (memLp_const _)).integrable_sq
  have hscale := hTi.const_mul (4:ℝ)
  calc
    _ ≤ ∫ ζ in E, 4 * (T ζ-s*b)^2 ∂P := by
      refine integral_mono_ae hS.integrable_sq.integrableOn hscale.integrableOn ?_
      filter_upwards [ae_restrict_mem₀ hE,ae_restrict_of_ae hSt] with ζ hz h
      change 2 * (L+1) * s < S ζ at hz
      have h1 : 0 ≤ S ζ := by nlinarith
      have h2 : S ζ ≤ 2 * (T ζ - s*b) := by nlinarith [mul_le_mul_of_nonneg_left hb hs0]
      exact (pow_le_pow_left₀ h1 h2 2).trans_eq (by ring)
    _ ≤ ∫ ζ, 4 * (T ζ-s*b)^2 ∂P :=
      setIntegral_le_integral hscale (ae_of_all P fun ζ => by positivity)
    _ = 4 * variance f μ * (∑' i, (a i)^2) := by
      rw [integral_const_mul, mul_assoc]
      exact congrArg (fun z : ℝ => 4 * z) hvar'
    _ ≤ c * variance id μ * (∑' i, (a i)^2) :=
      mul_le_mul_of_nonneg_right hv (tsum_nonneg fun _ => sq_nonneg _)
    _ = _ := by rw [mul_assoc]; exact congrArg (fun z : ℝ => c * z) hvar.symm

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
