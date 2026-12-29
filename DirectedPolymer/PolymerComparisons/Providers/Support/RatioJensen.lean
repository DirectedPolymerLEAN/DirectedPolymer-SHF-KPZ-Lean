module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.RatioMixture
public import DirectedPolymer.PolymerComparisons.Providers.Support.Minorants
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/-- Each affine minorant passes through a countable weighted sum. -/
lemma ratio_jensen {ι : Type*} {q : ι → ℝ≥0∞} {Y : ι → ℝ} {R U : ℝ}
    (h1 : (∑' i, q i) = 1) (hpos : ∀ i, 0 < Y i) (hr : 0 < R)
    (hR : HasSum (fun i => (q i).toReal * Y i) R)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hU : HasSum (fun i => (q i).toReal * f (Y i)) U) : f R ≤ U := by
  by_contra! hu
  obtain ⟨b,k,hb,hlt⟩ := positive_support_line hf R hr U hu
  have hq : HasSum (fun i => (q i).toReal) 1 := by
    simpa only [h1, ENNReal.toReal_one] using ratio_sum_toReal (h1.trans_ne ENNReal.one_ne_top)
  have he := (hq.mul_right b).add (hR.mul_left k)
  have hle : 1 * b + k * R ≤ U := by
    refine hasSum_le (fun i => ?_) he hU
    calc
      _ = (q i).toReal * (b + k * Y i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ (hpos i)) ENNReal.toReal_nonneg
  rw [one_mul] at hle
  exact hlt.not_ge hle

lemma ratio_conditional_jensen {ι : Type*} [Countable ι] {Ω : Type*}
    {F G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hF : F ≤ mΩ) (hG : G ≤ mΩ) (hFG : Indep F G P)
    {q : ι → Ω → ℝ≥0∞} (hq : ∀ i, Measurable[F] (q i))
    (h1 : ∀ᵐ η ∂P, (∑' i, q i η) = 1)
    {Y : ι → Ω → ℝ} {μ : Measure ℝ}
    (hY : ∀ i, Measurable[G] (Y i)) (hl : ∀ i, μ = P.map (Y i))
    (hp : ∀ᵐ y ∂μ, 0 < y) (hi : Integrable (id : ℝ → ℝ) μ)
    {R : Ω → ℝ} (hr : ∀ᵐ η ∂P, 0 < R η)
    (hR : ∀ᵐ η ∂P, HasSum (fun i => (q i η).toReal * Y i η) (R η))
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hint : Integrable f μ) :
    Integrable (f ∘ R) P ∧ ∀ᵐ η ∂P, P[f ∘ R | F] η ≤ ∫ y, f y ∂μ := by
  obtain ⟨S,hS,hiS,_⟩ := ratio_mixture hF hG hFG hq h1 hY hl hi
  obtain ⟨U,hU,hiU,hcU⟩ := ratio_mixture hF hG hFG hq h1 hY hl hint
  have hiR : Integrable R P := by
    apply hiS.congr
    filter_upwards [hS,hR] with η hs ht
    exact hs.unique ht
  have hpos (i : ι) : ∀ᵐ η ∂P, 0 < Y i η :=
    ae_of_ae_map ((hY i).mono hG le_rfl).aemeasurable (p := fun y => 0 < y)
      (by rw [← hl i]; exact hp)
  have hle : (f ∘ R) ≤ᵐ[P] U := by
    filter_upwards [h1, ae_all_iff.mpr hpos, hr, hR, hU] with η hq' hp' hr' ht hu
    exact ratio_jensen (q := fun i => q i η) hq' hp' hr' ht hf hu
  have hm : AEStronglyMeasurable (f ∘ R) P := by
    have hg := (hf.continuousOn isOpen_Ioi).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Ioi
    apply (hg.comp_aemeasurable hiR.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hr] with η hη
    exact Set.piecewise_eq_of_mem _ _ _ (Set.mem_Ioi.mpr hη)
  obtain ⟨b,k,hb,_⟩ := positive_support_line hf 1 zero_lt_one (f 1 - 1) (by linarith)
  have hi' : Integrable (f ∘ R) P :=
    integrable_of_le_of_le hm (hr.mono fun η hη => hb (R η) hη) hle
      ((integrable_const b).add (hiR.const_mul k)) hiU
  exact ⟨hi', (condExp_mono hi' hiU hle (m := F)).trans_eq hcU⟩

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
