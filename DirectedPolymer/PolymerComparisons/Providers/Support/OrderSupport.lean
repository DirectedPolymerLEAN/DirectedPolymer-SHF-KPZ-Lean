module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.Minorants
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

lemma compare_on_support {μ ν : Measure ℝ} (h : ConvexOrder μ ν) {S : Set ℝ}
    (hs : (1:ℝ) ∈ S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {f : ℝ → ℝ} (hf : Integrable f ν)
    (hl : ∀ x ∈ S, ∀ a < f x, ∃ b k : ℝ, (∀ y ∈ S, b + k*y ≤ f y) ∧ a < b + k*x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  have := h.1
  have := h.2.1
  obtain ⟨g,hc,hi,hm,hb,ht⟩ := convex_approximants hs hl
  have h1 := hi μ h.2.2.1
  have h2 := hi ν h.2.2.2.1
  have hcmp (n : ℕ) : (∫ x, g n x ∂μ) ≤ ∫ x, f x ∂ν :=
    (h.2.2.2.2 _ (hc n) (h1 n) (h2 n)).trans
      (integral_mono_ae (h2 n) hf (hν.mono fun x hx => hb x hx n))
  have htμ : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) :=
    hμ.mono fun x hx => ht x hx
  have hmeas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h1 n).1) htμ
  let G := fun n x => ENNReal.ofReal (g n x - g 0 x)
  have ht' : Tendsto (fun n => ∫⁻ x, G n x ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x - g 0 x) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => ((h1 n).sub (h1 0)).aemeasurable.ennreal_ofReal
    · exact Eventually.of_forall fun x _ _ hij =>
        ENNReal.ofReal_le_ofReal (sub_le_sub (hm x hij) le_rfl)
    · exact htμ.mono fun x hx => ENNReal.tendsto_ofReal (hx.sub_const _)
  have hu : (∫⁻ x, ENNReal.ofReal (f x - g 0 x) ∂μ) ≤
      ENNReal.ofReal ((∫ x, f x ∂ν) - ∫ x, g 0 x ∂μ) := by
    apply le_of_tendsto ht'
    refine Eventually.of_forall fun n => ?_
    dsimp only [G]
    have hn : 0 ≤ᵐ[μ] (fun x => g n x - g 0 x) :=
      Eventually.of_forall fun x => sub_nonneg.mpr (hm x (Nat.zero_le _))
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => g n x - g 0 x) ((h1 n).sub (h1 0)) hn,
      integral_sub (h1 n) (h1 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (hcmp n) le_rfl)
  have hn : 0 ≤ᵐ[μ] (fun x => f x - g 0 x) :=
    hμ.mono fun x hx => sub_nonneg.mpr (hb x hx 0)
  have hd : Integrable (f - g 0) μ :=
    ⟨hmeas.sub (h1 0).1, (hasFiniteIntegral_iff_ofReal hn).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  have hf' : Integrable f μ := by simpa only [sub_add_cancel] using hd.add (h1 0)
  exact ⟨hf', le_of_tendsto
    (integral_tendsto_of_tendsto_of_monotone h1 hf' (Eventually.of_forall hm) htμ)
    (Eventually.of_forall hcmp)⟩

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
