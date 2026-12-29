module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/- A single site can be visited at most once on each path. The truncated
partition function is therefore a concave test of this site's weight. -/
lemma affine_truncation_le {μ ν : Measure ℝ} (h : ConvexOrder μ ν)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x) (C D a : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 ≤ a) :
    (∫⁻ x, min (ENNReal.ofReal (C + D * max x 0)) (ENNReal.ofReal a) ∂ν) ≤
      ∫⁻ x, min (ENNReal.ofReal (C + D * max x 0)) (ENNReal.ofReal a) ∂μ := by
  have := h.1
  have := h.2.1
  let f (x : ℝ) := min (C + D * x) a
  have hi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hr : Integrable id ρ) :
      Integrable f ρ := ((integrable_const C).add (hr.const_mul D)).inf (integrable_const a)
  have he (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hr : Integrable id ρ)
      (hp : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (∫⁻ x, min (ENNReal.ofReal (C + D * max x 0)) (ENNReal.ofReal a) ∂ρ) =
        ENNReal.ofReal (∫ x, f x ∂ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi ρ hr)
      (hp.mono fun _ hx => le_min (add_nonneg hC (mul_nonneg hD hx)) ha)]
    refine lintegral_congr_ae (hp.mono fun x hx => ?_)
    simp only [max_eq_left hx, ← ENNReal.ofReal_min]
    rfl
  have hf : ConcaveOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    simp only [f, smul_eq_mul]
    apply le_min
    · calc
        _ ≤ r * (C + D * x) + s * (C + D * y) := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
        _ = _ := by linear_combination C * hrs
    · calc
        _ ≤ r * a + s * a := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hr)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
        _ = a := by rw [← add_mul, hrs, one_mul]
  rw [he μ h.2.2.1 hμ, he ν h.2.2.2.1 hν]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using
    h.2.2.2.2 _ hf.neg (hi μ h.2.2.1).neg (hi ν h.2.2.2.1).neg

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
