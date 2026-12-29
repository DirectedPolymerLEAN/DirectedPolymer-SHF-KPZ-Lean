module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

/-- The strong law on a selected sequence of distinct product coordinates. -/
lemma spine_strong_law {ι α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (σ : ℕ → ι) (hs : Function.Injective σ)
    (g : α → ℝ) (hm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ι => μ),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (z (σ i))) / n)
        atTop (𝓝 (∫ y, g y ∂μ)) := by
  let Q := Measure.infinitePi (fun _ : ι => μ)
  let X := fun (i : ℕ) (z : ι → α) => g (z (σ i))
  have hl (i : ℕ) : IdentDistrib (X i) g Q μ := by
    have h : IdentDistrib (fun z : ι → α => z (σ i)) id Q μ :=
      ⟨(measurable_pi_apply _).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval (fun _ : ι => μ) (σ i)).trans Measure.map_id.symm⟩
    exact h.comp hm
  have hi : iIndepFun X Q :=
    (iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ => g) (fun _ => hm)).precomp hs
  rw [← (hl 0).integral_eq]
  exact strong_law_ae_real X ((hl 0).integrable_iff.mpr hg)
    (fun _ _ hij => hi.indepFun hij) (fun i => (hl i).trans (hl 0).symm)

/-- Integrability and mean of the log increment mass. -/
lemma spine_log_mass {d : ℕ+} (p : PMF (LatticeSite d))
    (h : referenceWalkIncrementEntropy p < ∞) :
    Integrable (fun z => Real.log (p z).toReal) p.toMeasure ∧
    (∫ z, Real.log (p z).toReal ∂p.toMeasure) = -(referenceWalkIncrementEntropy p).toReal := by
  let X := fun z => -Real.log (p z).toReal
  have hm : Measurable X := measurable_of_countable _
  have hn : 0 ≤ᵐ[p.toMeasure] X := ae_of_all _ fun z =>
    neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one z)))
  have he : (∫⁻ z, ENNReal.ofReal (X z) ∂p.toMeasure) = referenceWalkIncrementEntropy p := by
    rw [lintegral_countable', referenceWalkIncrementEntropy]
    refine tsum_congr fun z => ?_
    rw [PMF.toMeasure_apply_singleton p z (measurableSet_singleton _), mul_comm,
      Real.negMulLog_eq_neg]
    change _ = ENNReal.ofReal (-((p z).toReal * Real.log (p z).toReal))
    rw [← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.apply_ne_top z)]
  have hx : Integrable X p.toMeasure := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt h)⟩
  have hmean := integral_eq_lintegral_of_nonneg_ae hn hx.aestronglyMeasurable
  rw [he] at hmean
  refine ⟨by simpa [X] using hx.neg, ?_⟩
  simpa only [X, integral_neg, neg_neg] using congrArg Neg.neg hmean

lemma spine_positive_masses {d : ℕ+} (p : PMF (LatticeSite d)) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => p.toMeasure), ∀ i, p (z i) ≠ 0 := by
  have h : ∀ᵐ a ∂p.toMeasure, p a ≠ 0 := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff p (Set.to_countable _).measurableSet]
    exact Set.disjoint_left.mpr fun a ha hna => hna ((p.mem_support_iff a).mp ha)
  apply ae_all_iff.mpr
  intro i
  have hi : MeasurePreserving (fun z : ℕ → LatticeSite d => z i)
      (Measure.infinitePi (fun _ : ℕ => p.toMeasure)) p.toMeasure :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) i⟩
  exact hi.quasiMeasurePreserving.ae h

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
