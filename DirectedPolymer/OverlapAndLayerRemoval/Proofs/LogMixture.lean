module
public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLogBounds
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

open FreeEnergy

/-- A common first moment controls the positive log. One term of positive mass
controls the negative log. No independence of the mixture components is used. -/
theorem log_mixture_bound {ι : Type*} [Countable ι] (r : PMF ι)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ≥0∞) (U : Ω → ℝ≥0∞) (c : ℝ)
    (hu : ∀ η, U η = ∑' i, r i * X i η)
    (hx : ∀ i, AEMeasurable (X i) P ∧ (∫⁻ η, X i η ∂P) = 1 ∧
      (∀ᵐ η ∂P, 0 < X i η ∧ X i η < ∞) ∧
      Integrable (fun η => Real.log (X i η).toReal) P ∧
      (∫ η, Real.log (X i η).toReal ∂P) = c) :
    (∀ᵐ η ∂P, 0 < U η ∧ U η < ∞) ∧
    Integrable (fun η => Real.log (U η).toReal) P ∧
    c ≤ ∫ η, Real.log (U η).toReal ∂P := by
  have hm (i) : AEMeasurable (fun η => r i * X i η) P :=
    aemeasurable_const.mul (hx i).1
  have hmu : AEMeasurable U P := by
    rw [funext hu]
    exact AEMeasurable.tsum hm
  have hmean : (∫⁻ η, U η ∂P) = 1 := by
    rw [funext hu, lintegral_tsum hm]
    refine Eq.trans (tsum_congr ?_) r.tsum_coe
    intro i
    rw [lintegral_const_mul' (r i) _ (r.apply_ne_top i), (hx i).2.1, mul_one]
  have hf := ae_lt_top' hmu (by rw [hmean]; exact ENNReal.one_ne_top)
  obtain ⟨i,hi⟩ := r.support_nonempty
  have hr := (r.mem_support_iff i).mp hi
  have hr' := ENNReal.toReal_pos hr (r.apply_ne_top i)
  have hle (η) : r i * X i η ≤ U η := by
    rw [hu]
    exact ENNReal.le_tsum (f := fun j => r j * X j η) i
  have hpos : ∀ᵐ η ∂P, 0 < U η ∧ U η < ∞ := by
    filter_upwards [hf,(hx i).2.2.1] with η hη hxi
    exact ⟨lt_of_lt_of_le (ENNReal.mul_pos_iff.mpr ⟨pos_iff_ne_zero.mpr hr,hxi.1⟩) (hle η), hη⟩
  have hiU := integrable_toReal_of_lintegral_ne_top hmu (by rw [hmean]; exact ENNReal.one_ne_top)
  have hlog : Integrable (fun η => Real.log (U η).toReal) P := by
    refine integrable_of_le_of_le hmu.ennreal_toReal.log.aestronglyMeasurable ?_
      (Eventually.of_forall fun η => Real.log_le_self ENNReal.toReal_nonneg)
      ((integrable_const (Real.log (r i).toReal)).add (hx i).2.2.2.1) hiU
    filter_upwards [hf,(hx i).2.2.1] with η hη hxi
    have hp := ENNReal.toReal_pos hxi.1.ne' hxi.2.ne
    have he := ENNReal.toReal_mono hη.ne (hle η)
    rw [ENNReal.toReal_mul] at he
    exact (Real.log_mul hr'.ne' hp.ne').symm.le.trans (Real.log_le_log (mul_pos hr' hp) he)
  have hall := ae_all_iff.mpr (fun i => (hx i).2.2.1)
  refine ⟨hpos,hlog,expected_log_countable_mixture_ge_ae P (fun i => r i) r.tsum_coe
    (fun i η => (X i η).toReal) ?_ U (hf.mono fun _ h => h.ne) ?_ hlog
    (fun i => (hx i).2.2.2.1) c (fun i => (hx i).2.2.2.2)⟩
  · exact hall.mono fun _ h i => ENNReal.toReal_pos (h i).1.ne' (h i).2.ne
  · filter_upwards [hall] with η hη
    rw [hu]
    exact le_of_eq (tsum_congr fun i => by rw [ENNReal.ofReal_toReal (hη i).2.ne])

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
