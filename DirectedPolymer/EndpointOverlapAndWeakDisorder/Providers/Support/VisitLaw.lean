module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.TestFunction
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.FiniteEnergy
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.WeightsOmission
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open PredictiveOverlapAndSecondMoments OverlapAndLayerRemoval.Proofs

variable {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {π : ι → ℝ} {Y : ι → Ω → ℝ}

/-- Integrate a centered one-site indicator against the difference of the
restored mass and an arbitrary constant fixed before resampling the layer. -/
theorem visit_test_coordinate (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (hi : iIndepFun Y P) (hy : ∀ i η, 0 < Y i η)
    (hm : ∀ i, Integrable (Y i) P) (he : ∀ i, (∫ η, Y i η ∂P) = 1)
    (i : ι) (U c : ℝ) :
    U * π i * (∫ η, max 0 (Y i η - 1) ∂P) ≤
      ∫ η, |U * (∑' j, π j * Y j η) - c| ∂P := by
  let Z := fun η => ∑' j, π j * Y j η
  let D := fun η => if 1 < Y i η then (1 : ℝ) else 0
  let m := ∫ η, D η ∂P
  have hb (η) : D η ∈ Set.Icc (0:ℝ) 1 := by
    unfold D
    split <;> simp
  have hd : Integrable D P := by
    have hd' : AEMeasurable D P := by
      exact (measurable_const.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const).comp_aemeasurable (hm i).aemeasurable
    apply (integrable_const (1 : ℝ)).mono' hd'.aestronglyMeasurable
    exact Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (hb η).1]; exact (hb η).2
  have hm₀ : 0 ≤ m := integral_nonneg fun η => (hb η).1
  have hm₁ : m ≤ 1 := by
    simpa using integral_mono hd (integrable_const (1:ℝ)) (fun η => (hb η).2)
  have hpos (j) : ∀ᵐ η ∂P, 0 < Y j η := Eventually.of_forall (hy j)
  have htest := threshold hp hs hi hpos hm he i D (fun _ => rfl) hd hb
  obtain ⟨_,hZ,hmean⟩ := weights_mean_one hp hs hpos hm he
  let V := fun η => U * Z η - c
  have hv : Integrable V P := (hZ.const_mul U).sub (integrable_const _)
  have hdv : Integrable (fun η => D η * V η) P := hv.bdd_mul hd.1
    (c := 1) (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (hb η).1]; exact (hb η).2)
  have hdz : Integrable (fun η => D η * Z η) P := hZ.bdd_mul hd.1
    (c := 1) (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (hb η).1]; exact (hb η).2)
  have hprod : (∫ η, D η * V η ∂P) = U * (∫ η, D η * Z η ∂P) - c * m := by
    unfold m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hdz.const_mul _) (hd.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun η => by dsimp [V]; ring)
  have hev : (∫ η, V η ∂P) = U - c := by
    unfold V
    rw [integral_sub (hZ.const_mul _) (integrable_const _), integral_const_mul, hmean]
    simp
  have hle : (∫ η, D η * V η - m * V η ∂P) ≤ ∫ η, |V η| ∂P := by
    apply integral_mono (hdv.sub (hv.const_mul m)) hv.abs
    intro η
    change D η * V η - m * V η ≤ |V η|
    rw [← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
        ⟨by linarith only [(hb η).1, hm₁], by linarith only [(hb η).2,hm₀]⟩))
  rw [integral_sub hdv (hv.const_mul _),hprod,integral_const_mul,hev] at hle
  change (∫ η, D η * Z η ∂P) = m + π i * _ at htest
  rw [htest] at hle
  exact le_trans (by ring_nf; exact le_rfl) hle

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
