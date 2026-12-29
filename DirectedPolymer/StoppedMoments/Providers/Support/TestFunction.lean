module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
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

/-- Auxiliary function for bounding the second moment up to the first crossing. -/
noncomputable def crossingTest (b w : ℝ) : ℝ :=
  2 * (Set.Ioi b).indicator (fun z : ℝ => z^2) w - w^2 + 2*b*w

lemma test_measurable (b : ℝ) : Measurable (crossingTest b) := by
  unfold crossingTest
  exact ((measurable_const.mul ((measurable_id.pow_const 2).indicator measurableSet_Ioi)).sub
    (measurable_id.pow_const 2)).add (measurable_const.mul measurable_id)

lemma test_ge {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) : w^2 ≤ crossingTest b w := by
  unfold crossingTest
  by_cases h : b < w
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
    nlinarith
  rw [Set.indicator_of_notMem (show w ∉ Set.Ioi b from h)]
  nlinarith

lemma test_low {b w : ℝ} (h : w ≤ b) : crossingTest b w = -(w^2) + 2*b*w := by
  simp [crossingTest, Set.indicator_of_notMem (show w ∉ Set.Ioi b from not_lt.mpr h)]

lemma test_bound {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → ℝ} {s b : ℝ} (hb : 0 ≤ b) (hs : s ≤ b)
    (hn : ∀ ζ, 0 ≤ S ζ) (hm : Measurable S) (h₂ : MemLp S 2 P)
    (hmean : (∫ ζ, S ζ ∂P) = s)
    (ht : (∫ ζ in {ζ | b < S ζ}, (S ζ)^2 ∂P) ≤
      (1/2:ℝ) * ∫ ζ, (S ζ - s)^2 ∂P) :
    (∫⁻ ζ, ENNReal.ofReal (crossingTest b (S ζ)) ∂P) ≤ ENNReal.ofReal (crossingTest b s) := by
  let E := {ζ | b < S ζ}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  let T := E.indicator (fun ζ => S ζ ^ 2)
  have he : (fun ζ => crossingTest b (S ζ)) =
      fun ζ => 2 * T ζ - S ζ ^ 2 + 2*b*S ζ := by
    ext ζ
    by_cases h : b < S ζ <;> simp [crossingTest,T,E,Set.indicator,h]
  have hi := h₂.integrable_sq
  have hT : Integrable T P := hi.indicator hE
  have hlin := (h₂.integrable (by norm_num)).const_mul (2*b)
  have hc : Integrable (fun ζ => 2 * T ζ - S ζ ^ 2) P := (hT.const_mul (2:ℝ)).sub hi
  have hv : (∫ ζ, (S ζ-s)^2 ∂P) = (∫ ζ, S ζ^2 ∂P) - s^2 := by
    rw [← hmean, ← variance_eq_integral hm.aemeasurable, variance_eq_sub h₂]
    rfl
  rw [hv, ← integral_indicator hE] at ht
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ζ => crossingTest b (S ζ))
    (by rw [he]; exact hc.add hlin) (ae_of_all _ fun ζ => (sq_nonneg _).trans (test_ge hb (hn ζ)))]
  apply ENNReal.ofReal_le_ofReal
  rw [he, integral_add hc hlin, integral_sub (hT.const_mul _) hi,
    integral_const_mul, integral_const_mul, hmean, test_low hs]
  change (∫ ζ, T ζ ∂P) ≤ _ at ht
  linarith

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
